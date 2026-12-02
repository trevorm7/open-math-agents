import OMAStatements.S_mo_292725
import Mathlib

namespace MO292725Proof

open Polynomial

private lemma irreducible_comp_X_add_C {A : Type*} [CommRing A] (f : A[X]) (a : A) :
    Irreducible (f.comp (X + C a)) ↔ Irreducible f := by
  let e : A[X] ≃+* A[X] :=
    { toFun := fun p => p.comp (X + C a)
      invFun := fun p => p.comp (X - C a)
      left_inv := fun p => by
        dsimp only
        rw [comp_assoc]
        have h : (X + C a).comp (X - C a) = X := by simp
        rw [h, comp_X]
      right_inv := fun p => by
        dsimp only
        rw [comp_assoc]
        have h : (X - C a).comp (X + C a) = X := by simp
        rw [h, comp_X]
      map_mul' := fun p q => mul_comp p q (X + C a)
      map_add' := fun _ _ => add_comp }
  exact MulEquiv.irreducible_iff e.toMulEquiv

private lemma irreducible_unit_mul_iff {M : Type*} [CommMonoid M] {c p : M} (hc : IsUnit c) :
    Irreducible (c * p) ↔ Irreducible p := by
  obtain ⟨u, rfl⟩ := hc
  have hassoc : Associated (u * p) p := ⟨u⁻¹, by rw [mul_comm, ← mul_assoc, Units.inv_mul, one_mul]⟩
  exact hassoc.irreducible_iff

private lemma natDegree_reverse_of_coeff_zero_ne_zero {A : Type*} [Semiring A] {g : A[X]}
    (hg0 : g.coeff 0 ≠ 0) : g.reverse.natDegree = g.natDegree := by
  have ht : g.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hg0)
  rw [reverse_natDegree, ht, Nat.sub_zero]

private lemma reverse_reverse_of_coeff_zero_ne_zero {A : Type*} [Semiring A] {g : A[X]}
    (hg0 : g.coeff 0 ≠ 0) : g.reverse.reverse = g := by
  ext i
  rw [coeff_reverse, natDegree_reverse_of_coeff_zero_ne_zero hg0, coeff_reverse, revAt_invol]

private lemma reverse_map_eq_of_injective {A B : Type*} [Semiring A] [Semiring B]
    {ι : A →+* B} (hinj : Function.Injective ι) (g : A[X]) :
    (g.map ι).reverse = g.reverse.map ι := by
  ext i
  rw [coeff_reverse, coeff_map, natDegree_map_eq_of_injective hinj, coeff_map, coeff_reverse]

private lemma monic_dvd_map_of_isIntegrallyClosed {R K : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    {h : R[X]} (hh : h.Monic) {P Q : K[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hPQ : h.map (algebraMap R K) = P * Q) :
    ∃ p q : R[X], P = p.map (algebraMap R K) ∧ Q = q.map (algebraMap R K) := by
  have hint : ∀ {M N : K[X]}, M.Monic → h.map (algebraMap R K) = M * N →
      ∀ i, IsIntegral R (M.coeff i) := by
    intro M N hM hMN
    let L := AlgebraicClosure K
    have hMl_monic : (M.map (algebraMap K L)).Monic := hM.map _
    have hroots : ∀ r ∈ (M.map (algebraMap K L)).roots, IsIntegral R r := by
      intro r hr
      have hrootM : (M.map (algebraMap K L)).IsRoot r :=
        (mem_roots hMl_monic.ne_zero).mp hr
      have hrooth : (h.map (algebraMap R L)).IsRoot r := by
        have hmap : h.map (algebraMap R L) = (h.map (algebraMap R K)).map (algebraMap K L) := by
          rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq R K L]
        rw [hmap, hMN, Polynomial.map_mul, IsRoot.def, eval_mul, hrootM.eq_zero, zero_mul]
      exact ⟨h, hh, by simpa [IsRoot.def, eval_map] using hrooth⟩
    have hML_eq : M.map (algebraMap K L) = ((M.map (algebraMap K L)).roots.map fun r => X - C r).prod :=
      (IsAlgClosed.splits _).eq_prod_roots_of_monic hMl_monic
    have hcoeff_int : ∀ (s : Multiset L), (∀ r ∈ s, IsIntegral R r) →
        ∀ i, IsIntegral R ((s.map fun r => X - C r).prod.coeff i) := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro _ i; simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
        split_ifs
        · exact isIntegral_one
        · exact isIntegral_zero
      | cons r s ih =>
        intro hs i
        simp only [Multiset.map_cons, Multiset.prod_cons, sub_mul]
        rw [coeff_sub]
        have hr : IsIntegral R r := hs r (Multiset.mem_cons_self r s)
        have his := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
        have h1 : IsIntegral R ((X * (s.map fun r => X - C r).prod).coeff i) := by
          cases i with
          | zero => simp [isIntegral_zero]
          | succ j => rw [coeff_X_mul]; exact his j
        have h2 : IsIntegral R ((C r * (s.map fun r => X - C r).prod).coeff i) := by
          rw [coeff_C_mul]; exact hr.mul (his i)
        exact h1.sub h2
    intro i
    have hLi : IsIntegral R ((M.map (algebraMap K L)).coeff i) := by
      rw [hML_eq]; exact hcoeff_int _ hroots i
    rw [coeff_map] at hLi
    exact (isIntegral_algebraMap_iff (algebraMap K L).injective).mp hLi
  have hintP : ∀ i, IsIntegral R (P.coeff i) := hint hP hPQ
  have hintQ : ∀ i, IsIntegral R (Q.coeff i) := hint hQ (hPQ.trans (mul_comm P Q))
  have hlift : ∀ (M : K[X]), (∀ i, IsIntegral R (M.coeff i)) →
      ∃ m : R[X], M = m.map (algebraMap R K) := by
    intro M hintM
    have hmem : ∀ i, ∃ r : R, algebraMap R K r = M.coeff i :=
      fun i => IsIntegrallyClosed.isIntegral_iff.mp (hintM i)
    choose coeffR hcoeffR using hmem
    let m : R[X] := ∑ i ∈ Finset.range (M.natDegree + 1), C (coeffR i) * X ^ i
    have hm_map : m.map (algebraMap R K) = M := by
      ext i
      rw [coeff_map]
      simp only [m, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hi : i < M.natDegree + 1
      · rw [Finset.sum_eq_single i]
        · simp [hcoeffR i]
        · intro j _ hj; simp [hj.symm]
        · intro h; exact absurd (Finset.mem_range.mpr hi) h
      · rw [Finset.sum_eq_zero]
        · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
        · intro j hj; rw [Finset.mem_range] at hj; simp [show i ≠ j by omega]
    exact ⟨m, hm_map.symm⟩
  obtain ⟨p, hPeq⟩ := hlift P hintP
  obtain ⟨q, hQeq⟩ := hlift Q hintQ
  exact ⟨p, q, hPeq, hQeq⟩

private lemma reverse_irreducible {A : Type*} [CommRing A] [IsDomain A] {g : A[X]}
    (hg0 : g.coeff 0 ≠ 0) (hirr : Irreducible g) : Irreducible g.reverse := by
  have hg_ne : g ≠ 0 := fun h => hg0 (by simp [h])
  have hrev_rev : g.reverse.reverse = g := reverse_reverse_of_coeff_zero_ne_zero hg0
  constructor
  · intro hu
    have hdeg0 : g.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have hg_deg0 : g.natDegree = 0 := by
      rw [← hrev_rev]
      exact Nat.eq_zero_of_le_zero ((reverse_natDegree_le _).trans_eq hdeg0)
    have hrev_eq : g.reverse = g := by
      rw [eq_C_of_natDegree_eq_zero hg_deg0]; simp
    exact hirr.not_isUnit (hrev_eq ▸ hu)
  · intro p q hpq
    have hrev_mul : g = p.reverse * q.reverse := by
      rw [← hrev_rev, hpq, reverse_mul_of_domain]
    have hunit_from_rev : ∀ {u : A[X]}, u ∣ g.reverse → IsUnit u.reverse → IsUnit u := by
      intro u hu_dvd hu_rev
      have hur_deg : u.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hu_rev
      have hrev_c : u.reverse = C u.leadingCoeff := by
        rw [eq_C_of_natDegree_eq_zero hur_deg, coeff_zero_reverse]
      have hu_eq : u = C u.leadingCoeff * X ^ u.natDegree := by
        ext i
        by_cases hi : i = u.natDegree
        · subst hi; rw [coeff_C_mul_X_pow, if_pos rfl]; rfl
        · rw [coeff_C_mul_X_pow, if_neg hi]
          by_cases hlt : i < u.natDegree
          · have h2 : u.reverse.coeff (u.natDegree - i) = 0 := by
              rw [hrev_c, coeff_C, if_neg (by omega)]
            rw [coeff_reverse, revAt_le (by omega), Nat.sub_sub_self hlt.le] at h2
            exact h2
          · exact coeff_eq_zero_of_natDegree_lt (by omega)
      have hu_deg0 : u.natDegree = 0 := by
        by_contra hpos
        have hX : X ∣ u := by
          rw [hu_eq, ← Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos), pow_succ]
          exact ⟨C u.leadingCoeff * X ^ (u.natDegree - 1), by ring⟩
        have hgr0 : g.reverse.coeff 0 = 0 := by
          obtain ⟨r, hr⟩ := hX.trans hu_dvd; rw [hr]; simp
        rw [coeff_zero_reverse] at hgr0
        exact hg_ne (leadingCoeff_eq_zero.mp hgr0)
      rw [hu_eq, hu_deg0, pow_zero, mul_one]
      rw [hrev_c] at hu_rev
      exact hu_rev
    rcases hirr.isUnit_or_isUnit hrev_mul with hpu | hqu
    · exact Or.inl (hunit_from_rev ⟨q, hpq⟩ hpu)
    · exact Or.inr (hunit_from_rev ⟨p, hpq.trans (mul_comm p q)⟩ hqu)

private theorem mo_292725_proof :
    ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
      [Field K] [Algebra R K] [IsFractionRing R K] (f : R[X]) (a : R),
      Irreducible f → IsUnit (f.eval a) → Irreducible (f.map (algebraMap R K)) := by
  intro R K _ _ _ _ _ _ f a hirr hunit
  let ι := algebraMap R K
  have hinj : Function.Injective ι := IsFractionRing.injective R K
  obtain ⟨u, hu⟩ := hunit
  let g : R[X] := C (↑u⁻¹ : R) * f.comp (X + C a)
  have hg_irr : Irreducible g := by
    have h1 : Irreducible (f.comp (X + C a)) := (irreducible_comp_X_add_C f a).mpr hirr
    exact (irreducible_unit_mul_iff (isUnit_C.mpr (Units.isUnit u⁻¹))).mpr h1
  have hg0 : g.coeff 0 = 1 := by
    have hev : g.eval 0 = 1 := by
      simp only [g, eval_mul, eval_C, eval_comp, eval_add, eval_X, zero_add, ← hu]
      exact Units.inv_mul u
    rwa [← coeff_zero_eq_eval_zero] at hev
  have hg0_ne : g.coeff 0 ≠ 0 := by rw [hg0]; exact one_ne_zero
  let h : R[X] := g.reverse
  have hh_irr : Irreducible h := reverse_irreducible hg0_ne hg_irr
  have hh_monic : h.Monic := by
    rw [Monic, leadingCoeff, natDegree_reverse_of_coeff_zero_ne_zero hg0_ne,
      coeff_reverse, revAt_le le_rfl, Nat.sub_self, hg0]
  have hh_map_irr : Irreducible (h.map ι) := by
    have hh_deg_pos : 0 < h.natDegree := by
      by_contra h0
      have hdeg0 : h.natDegree = 0 := by omega
      have hheq : h = 1 := by
        have hlc : h.coeff 0 = 1 := by
          have := hh_monic.leadingCoeff
          rwa [leadingCoeff, hdeg0] at this
        rw [eq_C_of_natDegree_eq_zero hdeg0, hlc, map_one]
      exact hh_irr.not_isUnit (hheq ▸ isUnit_one)
    constructor
    · intro hu_map
      have hdeg0 : (h.map ι).natDegree = 0 := natDegree_eq_zero_of_isUnit hu_map
      rw [natDegree_map_eq_of_injective hinj] at hdeg0
      omega
    · intro P Q hPQ
      have hP0 : P ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hPQ; exact (hh_monic.map ι).ne_zero hPQ
      have hQ0 : Q ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hPQ; exact (hh_monic.map ι).ne_zero hPQ
      by_cases hPdeg : P.natDegree = 0
      · left; rw [eq_C_of_natDegree_eq_zero hPdeg]
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 => hP0 (by rw [eq_C_of_natDegree_eq_zero hPdeg, h0, map_zero]))
      · by_cases hQdeg : Q.natDegree = 0
        · right; rw [eq_C_of_natDegree_eq_zero hQdeg]
          exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 => hQ0 (by rw [eq_C_of_natDegree_eq_zero hQdeg, h0, map_zero]))
        · exfalso
          let P' := C P.leadingCoeff⁻¹ * P
          let Q' := C Q.leadingCoeff⁻¹ * Q
          have hP'm : P'.Monic := by simpa [P', mul_comm] using monic_mul_leadingCoeff_inv hP0
          have hQ'm : Q'.Monic := by simpa [Q', mul_comm] using monic_mul_leadingCoeff_inv hQ0
          have hlc_prod : P.leadingCoeff * Q.leadingCoeff = 1 := by
            rw [← leadingCoeff_mul, ← hPQ, (hh_monic.map ι).leadingCoeff]
          have hPQ' : h.map ι = P' * Q' := by
            simp only [P', Q']
            calc h.map ι = P * Q := hPQ
              _ = C (P.leadingCoeff⁻¹ * Q.leadingCoeff⁻¹) * (P * Q) := by
                  rw [← mul_inv, hlc_prod, inv_one, map_one, one_mul]
              _ = (C P.leadingCoeff⁻¹ * P) * (C Q.leadingCoeff⁻¹ * Q) := by rw [map_mul]; ring
          obtain ⟨p, q, hPeq, hQeq⟩ := monic_dvd_map_of_isIntegrallyClosed hh_monic hP'm hQ'm hPQ'
          have hhpq : h = p * q := by
            apply Polynomial.map_injective ι hinj
            rw [Polynomial.map_mul, ← hPeq, ← hQeq, hPQ']
          rcases hh_irr.isUnit_or_isUnit hhpq with hpu | hqu
          · have : p.natDegree = 0 := natDegree_eq_zero_of_isUnit hpu
            have hP'd : P'.natDegree = 0 := by rw [hPeq, natDegree_map_eq_of_injective hinj, this]
            have : P'.natDegree = P.natDegree := by
              simp [P', natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hP0))]
            omega
          · have : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hqu
            have hQ'd : Q'.natDegree = 0 := by rw [hQeq, natDegree_map_eq_of_injective hinj, this]
            have : Q'.natDegree = Q.natDegree := by
              simp [Q', natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hQ0))]
            omega
  have hg_map_rev : (g.map ι).reverse = h.map ι := reverse_map_eq_of_injective hinj g
  have hg_map0_ne : (g.map ι).coeff 0 ≠ 0 := by
    rw [coeff_map, hg0, map_one]; exact one_ne_zero
  have hg_map_irr : Irreducible (g.map ι) := by
    have hr := reverse_irreducible (g := (g.map ι).reverse) ?_ (hg_map_rev ▸ hh_map_irr)
    · rwa [reverse_reverse_of_coeff_zero_ne_zero hg_map0_ne] at hr
    · rw [coeff_zero_reverse, leadingCoeff_ne_zero]
      intro h0; exact hg_map0_ne (by simp [h0])
  have hcomp_map : g.map ι = C (ι (↑u⁻¹ : R)) * (f.map ι).comp (X + C (ι a)) := by
    simp only [g, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp,
      Polynomial.map_add, Polynomial.map_X]
  rw [hcomp_map] at hg_map_irr
  have h2 : Irreducible ((f.map ι).comp (X + C (ι a))) := by
    have hu_inv : IsUnit (C (ι (↑u⁻¹ : R))) := isUnit_C.mpr (IsUnit.map ι (Units.isUnit u⁻¹))
    exact (irreducible_unit_mul_iff hu_inv).mp hg_map_irr
  exact (irreducible_comp_X_add_C (f.map ι) (ι a)).mp h2

end MO292725Proof

theorem OMA.solution : type_of% @OMA.S_mo_292725.main :=
  MO292725Proof.mo_292725_proof
