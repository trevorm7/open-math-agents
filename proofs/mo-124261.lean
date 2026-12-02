import OMAStatements.S_mo_124261
import Mathlib

namespace MO124261Proof

open OMA.S_mo_124261

private lemma factor_mem_normalClosure {n r : ℕ} (R : Fin r → Word n) (p : Factor n r) :
    factor R p ∈ Subgroup.normalClosure (rels R) := by
  unfold factor
  have hmem : (if p.2.2 then FreeGroup.mk (R p.2.1) else (FreeGroup.mk (R p.2.1))⁻¹) ∈
      Subgroup.normalClosure (rels R) := by
    have hr : FreeGroup.mk (R p.2.1) ∈ Subgroup.normalClosure (rels R) :=
      Subgroup.subset_normalClosure ⟨p.2.1, rfl⟩
    split_ifs
    · exact hr
    · exact inv_mem hr
  exact Subgroup.Normal.conj_mem inferInstance _ hmem (FreeGroup.mk p.1)

private lemma mem_normalClosure_iff_cert {n r : ℕ} (R : Fin r → Word n) (x : FreeGroup (Fin n)) :
    x ∈ Subgroup.normalClosure (rels R) ↔ ∃ cert : List (Factor n r), x = (cert.map (factor R)).prod := by
  constructor
  · intro hx
    let N : Subgroup (FreeGroup (Fin n)) :=
      { carrier := {g | ∃ cert : List (Factor n r), g = (cert.map (factor R)).prod}
        one_mem' := ⟨[], by simp⟩
        mul_mem' := by
          rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
          exact ⟨c₁ ++ c₂, by simp⟩
        inv_mem' := by
          rintro _ ⟨cert, rfl⟩
          refine ⟨(cert.map fun p => (p.1, p.2.1, !p.2.2)).reverse, ?_⟩
          induction cert with
          | nil => simp
          | cons p ps ih =>
            simp only [List.map_cons, List.prod_cons, mul_inv_rev, List.reverse_cons, List.map_append,
              List.prod_append]
            rw [ih]
            congr 1
            unfold factor
            cases p.2.2 <;> simp }
    have hN_normal : N.Normal := by
      refine ⟨fun g hg a => ?_⟩
      rcases hg with ⟨cert, rfl⟩
      have ha : FreeGroup.mk (FreeGroup.toWord a) = a := FreeGroup.mk_toWord
      rw [← ha]
      refine ⟨cert.map fun p => (FreeGroup.toWord a ++ p.1, p.2.1, p.2.2), ?_⟩
      induction cert with
      | nil =>
        simp only [List.map_nil, List.prod_nil, mul_one, mul_inv_cancel]
      | cons p ps ih =>
        simp only [List.map_cons, List.prod_cons]
        have hstep : FreeGroup.mk (FreeGroup.toWord a) * (factor R p * (ps.map (factor R)).prod) *
            (FreeGroup.mk (FreeGroup.toWord a))⁻¹ =
            (FreeGroup.mk (FreeGroup.toWord a) * factor R p * (FreeGroup.mk (FreeGroup.toWord a))⁻¹) *
            (FreeGroup.mk (FreeGroup.toWord a) * (ps.map (factor R)).prod *
              (FreeGroup.mk (FreeGroup.toWord a))⁻¹) := by group
        rw [hstep, ih]
        congr 1
        unfold factor
        have hmk : FreeGroup.mk (FreeGroup.toWord a ++ p.1) =
            FreeGroup.mk (FreeGroup.toWord a) * FreeGroup.mk p.1 := rfl
        rw [hmk, mul_inv_rev]
        group
    have hsub : rels R ⊆ (N : Set (FreeGroup (Fin n))) := by
      rintro g ⟨j, rfl⟩
      exact ⟨[([], j, true)], by simp [factor]⟩
    have hle : Subgroup.normalClosure (rels R) ≤ N :=
      Subgroup.normalClosure_le_normal hsub
    exact hle hx
  · rintro ⟨cert, rfl⟩
    exact list_prod_mem fun y hy => by
      rw [List.mem_map] at hy
      obtain ⟨p, _, rfl⟩ := hy
      exact factor_mem_normalClosure R p

private lemma presented_lift_eq_phi {n r : ℕ} (R : Fin r → Word n) (forward : Fin n → Word n)
    (φ : PresentedGroup (rels R) ≃* PresentedGroup (rels R))
    (hφ : ∀ i, φ (PresentedGroup.of i) = PresentedGroup.mk (rels R) (FreeGroup.mk (forward i)))
    (g : FreeGroup (Fin n)) :
    φ (PresentedGroup.mk (rels R) g) =
      PresentedGroup.mk (rels R) (FreeGroup.lift (fun j => FreeGroup.mk (forward j)) g) := by
  have hhom : ((φ : PresentedGroup (rels R) →* PresentedGroup (rels R)).comp (PresentedGroup.mk (rels R))) =
      (PresentedGroup.mk (rels R)).comp (FreeGroup.lift (fun j => FreeGroup.mk (forward j))) := by
    apply FreeGroup.ext_hom
    intro j
    simpa [PresentedGroup.of] using hφ j
  exact DFunLike.congr_fun hhom g

private theorem mo_124261_proof :
    ∀ (n r : ℕ) (R : Fin r → Word n) (forward : Fin n → Word n)
      (φ : PresentedGroup (rels R) ≃* PresentedGroup (rels R)),
      (∀ i, φ (PresentedGroup.of i) = PresentedGroup.mk (rels R) (FreeGroup.mk (forward i))) →
      ∀ i : Fin n, (∃ k, (candidate R forward i k).isSome) ∧
        ∀ k w, candidate R forward i k = some w →
          PresentedGroup.mk (rels R) (FreeGroup.mk w) = φ.symm (PresentedGroup.of i) := by
  intro n r R forward φ hφ i
  constructor
  · obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (φ.symm (PresentedGroup.of i))
    let w : Word n := FreeGroup.toWord u
    have hmk : PresentedGroup.mk (rels R) (FreeGroup.mk w) = φ.symm (PresentedGroup.of i) := by
      change PresentedGroup.mk (rels R) u = φ.symm (PresentedGroup.of i) at hu
      simpa [w, FreeGroup.mk_toWord] using hu
    have h1 : PresentedGroup.mk (rels R)
        (FreeGroup.lift (fun j => FreeGroup.mk (forward j)) (FreeGroup.mk w) * (FreeGroup.of i)⁻¹) = 1 := by
      rw [map_mul, map_inv, ← presented_lift_eq_phi R forward φ hφ, hmk,
        MulEquiv.apply_symm_apply]
      change PresentedGroup.of i * (PresentedGroup.of i)⁻¹ = 1
      exact mul_inv_cancel _
    have hmem : FreeGroup.lift (fun j => FreeGroup.mk (forward j)) (FreeGroup.mk w) * (FreeGroup.of i)⁻¹ ∈
        Subgroup.normalClosure (rels R) :=
      (QuotientGroup.eq_one_iff _).mp h1
    obtain ⟨cert, hcert⟩ := (mem_normalClosure_iff_cert R _).mp hmem
    refine ⟨Encodable.encode (w, cert), ?_⟩
    unfold candidate
    rw [Encodable.encodek]
    dsimp only
    rw [if_pos hcert]
    rfl
  · intro k w hcand
    unfold candidate at hcand
    cases hdec : (Encodable.decode k : Option (Word n × List (Factor n r))) with
    | none => rw [hdec] at hcand; simp at hcand
    | some p =>
      rcases p with ⟨w', cert⟩
      rw [hdec] at hcand
      dsimp only at hcand
      split_ifs at hcand with heq
      simp only [Option.some.injEq] at hcand
      subst hcand
      have hmem : FreeGroup.lift (fun j => FreeGroup.mk (forward j)) (FreeGroup.mk w') * (FreeGroup.of i)⁻¹ ∈
          Subgroup.normalClosure (rels R) :=
        (mem_normalClosure_iff_cert R _).mpr ⟨cert, heq⟩
      have h1 : PresentedGroup.mk (rels R)
          (FreeGroup.lift (fun j => FreeGroup.mk (forward j)) (FreeGroup.mk w') * (FreeGroup.of i)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hmem
      rw [map_mul, map_inv, ← presented_lift_eq_phi R forward φ hφ] at h1
      have h2 : φ (PresentedGroup.mk (rels R) (FreeGroup.mk w')) = PresentedGroup.of i :=
        eq_of_mul_inv_eq_one h1
      exact (φ.eq_symm_apply.mpr h2)

end MO124261Proof

theorem OMA.solution : type_of% @OMA.S_mo_124261.main :=
  MO124261Proof.mo_124261_proof
