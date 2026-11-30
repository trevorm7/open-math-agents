import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H1_R1
import Mathlib

/-!
# Reduction of `Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H1.R1.H1`

Reduces the single-prime `q = 3` (`3 <= e`) `Even a` Cunningham-chain target into four
pairwise-disjoint, strictly sharpened hypotheses using:
1. Finite low-exponent closure (`a < 20`, directly bounded via `S subset Icc 3 u`).
2. Unified single-formula Graham leaf collapse (`graham_pow3`) with exact `3`-adic valuation
   budget `sum_{r in L_c(3)} v_3(r + 1) <= e`, zero-child overrides (`beta r = 1 + 1/r` when
   `r | 2 ^ a + 1` or `r | 1 + 3 ^ e`), `R23` (`beta 23 = 64/61`), uniform one-step parent bound
   `beta r = 2 * (r + 1) / (2 * r - 1)` for all other `3 | r + 1`, and 4-way `beta 7`.
3. Complete closure of `e = 3` (`c = 27`, all `Even a`), complete closure of `e = 4` with
   `a % 4 = 2`, and complete empty kill of all `e % 4 = 2` with `a % 4 = 2` (`5 ^ 2 | LHS`).
4. Forced `7 in S` up to `e <= 8` (`H1`, `H2`) and `e = 5` (`H3`), forced `7 | 1 + 3 ^ e`
   zero-child lock for `e % 6 = 3`, 5-adic LTE `not (5 | a)` in `H1`, and sharp isolation of
   `e = 4, 4 | a` (`H4`: `{5, 7, 11, 13, 41} subset S`, `113 <= p0`, `L_c(3) = {5, 11, 41, p0}`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H1_R1_H1_R1

section RationalBounds

private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)
    (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private theorem B_anti {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
  have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem step_ge {c t p : ℕ} {x y : ℚ} (ht : 2 ≤ t) (hpt : t ≤ p)
    (hx : x ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hy : (1 + 1 / (c : ℚ)) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ≤ y) :
    (1 + 1 / (c : ℚ)) * x ≤ y :=
  (mul_le_mul_of_nonneg_left (hx.trans (B_anti ht hpt)) (by positivity)).trans hy

private theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ r ∈ P.filter (fun r => g r ∉ P), β r := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hrP, hrmin⟩ : ∃ r ∈ P, ∀ p ∈ P, r ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgr : g r ∉ P := fun h => absurd (hrmin _ h) (not_le.mpr (hlt r hrP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase r → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase r) (by rw [Finset.card_erase_of_mem hrP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hrL : r ∈ P.filter (fun r => g r ∉ P) := Finset.mem_filter.mpr ⟨hrP, hgr⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun r => g r ∉ P)).erase r, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hr0 : (0 : ℚ) ≤ 1 + 1 / (r : ℚ) := by positivity
    have key : (1 + 1 / (r : ℚ)) * ∏ x ∈ (P.erase r).filter (fun x => g x ∉ P.erase r), β x ≤
        β r * ∏ x ∈ (P.filter (fun r => g r ∉ P)).erase r, β x := by
      by_cases hpar : ∃ p ∈ P, g p = r
      · obtain ⟨p, hpP, hpr⟩ := hpar
        have hpne : p ≠ r := by
          intro h
          have := hlt p hpP (hpr ▸ hrP)
          omega
        have hset : (P.erase r).filter (fun x => g x ∉ P.erase r) =
            insert p ((P.filter (fun r => g r ∉ P)).erase r) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxr, hxP⟩, hx⟩
            by_cases hgx : g x = r
            · left
              exact (hinj p hpP x hxP (hpr ▸ hrP) (hpr.trans hgx.symm)).symm
            · right
              exact ⟨hxr, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxr, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpr h⟩
            · exact ⟨⟨hxr, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun r => g r ∉ P)).erase r := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpr ▸ hrP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpr ▸ hrP)
        rwa [hpr] at this
      · have hset : (P.erase r).filter (fun x => g x ∉ P.erase r) =
            (P.filter (fun r => g r ∉ P)).erase r := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxr, hxP⟩, hx⟩
            exact ⟨hxr, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxr, hxP, hx⟩
            exact ⟨⟨hxr, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ r hrP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (r : ℚ)) * ∏ p ∈ P.erase r, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hrP).symm
      _ ≤ (1 + 1 / (r : ℚ)) * ∏ x ∈ (P.erase r).filter (fun x => g x ∉ P.erase r), β x :=
          mul_le_mul_of_nonneg_left ih' hr0
      _ ≤ β r * ∏ x ∈ (P.filter (fun r => g r ∉ P)).erase r, β x := key
      _ = ∏ r ∈ P.filter (fun r => g r ∉ P), β r := Finset.mul_prod_erase _ β hrL

private theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a →
    (∀ r ∈ Q, a ≤ r) →
    (∀ r ∈ Q, ∀ r' ∈ Q, r < r' → 2 * r + 1 ≤ r') →
    ∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hrQ, hrmin⟩ : ∃ r ∈ Q, ∀ p ∈ Q, r ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have har : a ≤ r := hge r hrQ
    have ih' := ih (Q.erase r) (2 * r + 1) (by rw [Finset.card_erase_of_mem hrQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl r hrQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hrmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have har' : (a : ℚ) ≤ r := by exact_mod_cast har
    have hB0 : (0 : ℚ) ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hrQ]
    calc ((r : ℚ) + 1) / ((r : ℚ) - 1) * ∏ x ∈ Q.erase r, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) *
            ((((2 * r + 1 : ℕ) : ℚ) + 1) / (((2 * r + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((r : ℚ) + 1) / ((r : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem exists_minOddFac :
    ∃ g : ℕ → ℕ, ∀ p : ℕ,
      g p ∣ p + 1 ∧
      (g p = 1 → ∃ k, p + 1 = 2 ^ k) ∧
      (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → g p ≤ c) := by
  refine ⟨fun p => Nat.minFac ((p + 1) / 2 ^ (p + 1).factorization 2), fun p => ?_⟩
  beta_reduce
  have hN : p + 1 ≠ 0 := by omega
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
  have hodvd : (p + 1) / 2 ^ (p + 1).factorization 2 ∣ p + 1 := Dvd.intro_left _ hmul
  refine ⟨(Nat.minFac_dvd _).trans hodvd, ?_, ?_, ?_⟩
  · intro h
    have h1 : (p + 1) / 2 ^ (p + 1).factorization 2 = 1 := Nat.minFac_eq_one_iff.mp h
    exact ⟨(p + 1).factorization 2, by rw [h1, mul_one] at hmul; exact hmul.symm⟩
  · intro h
    have ho1 : (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 :=
      fun h' => h (Nat.minFac_eq_one_iff.mpr h')
    refine ⟨Nat.minFac_prime ho1, fun h2 => ?_⟩
    have hd := Nat.minFac_dvd ((p + 1) / 2 ^ (p + 1).factorization 2)
    rw [h2] at hd
    exact Nat.not_dvd_ordCompl Nat.prime_two hN hd
  · intro c hc hc2 hcd
    apply Nat.minFac_le_of_dvd hc.two_le
    have h1 : c ∣ 2 ^ (p + 1).factorization 2 * ((p + 1) / 2 ^ (p + 1).factorization 2) := by
      rw [hmul]; exact hcd
    exact (Nat.Coprime.dvd_mul_left
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes hc Nat.prime_two).mpr hc2))).mp h1

private theorem mersenne_small {r k : ℕ} (hr : r.Prime) (hk : r + 1 = 2 ^ k) (hlt : r < 8191) :
    r = 3 ∨ r = 7 ∨ r = 31 ∨ r = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hr)


private theorem one_step_anti {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    2 * ((y : ℚ) + 1) / (2 * (y : ℚ) - 1) ≤ 2 * ((x : ℚ) + 1) / (2 * (x : ℚ) - 1) := by
  have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
  have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem one_step_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ 2 * ((p : ℚ) + 1) / (2 * (p : ℚ) - 1) ∧
    2 * ((p : ℚ) + 1) / (2 * (p : ℚ) - 1) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  constructor
  · rw [one_add_div hp0, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private theorem prod_split_small_tail {T A : Finset ℕ} {f g : ℕ → ℚ} {c : ℚ} {B : ℕ}
    (hcard : T.card ≤ B) (hAB : A.card ≤ B)
    (hf_pos : ∀ r ∈ T, 0 ≤ f r) (hfg : ∀ r ∈ T, f r ≤ g r)
    (hg_small : ∀ a ∈ A, c ≤ g a) (hc1 : 1 ≤ c)
    (hg_tail : ∀ r ∈ T, r ∉ A → g r ≤ c) :
    ∏ r ∈ T, f r ≤ (∏ a ∈ A, g a) * c ^ (B - A.card) := by
  classical
  have h1 : ∏ r ∈ T, f r ≤ ∏ r ∈ T, g r := Finset.prod_le_prod hf_pos hfg
  have hsplit := Finset.prod_filter_mul_prod_filter_not T (fun r => r ∈ A) g
  set Ts := T.filter (fun r => r ∈ A)
  set Tt := T.filter (fun r => r ∉ A)
  have hsub : Ts ⊆ A := fun r hr => (Finset.mem_filter.mp hr).2
  have hg_pos_Ts : ∀ r ∈ Ts, 0 ≤ g r := fun r hr =>
    (hf_pos r (Finset.mem_filter.mp hr).1).trans (hfg r (Finset.mem_filter.mp hr).1)
  have hg_pos_Tt : ∀ r ∈ Tt, 0 ≤ g r := fun r hr =>
    (hf_pos r (Finset.mem_filter.mp hr).1).trans (hfg r (Finset.mem_filter.mp hr).1)
  have hTt_le : ∏ r ∈ Tt, g r ≤ c ^ Tt.card := by
    have h := Finset.prod_le_prod hg_pos_Tt (fun r hr => hg_tail r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2)
    simpa only [Finset.prod_const] using h
  have hcard_sum : Ts.card + Tt.card = T.card := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      Finset.sum_filter_add_sum_filter_not T (fun r => r ∈ A) (fun _ => (1 : ℕ))
  have hTs_le_A : Ts.card ≤ A.card := Finset.card_le_card hsub
  have hTt_le_exp : Tt.card ≤ (A \ Ts).card + (B - A.card) := by
    have hsdiff : (A \ Ts).card = A.card - Ts.card := Finset.card_sdiff_of_subset hsub
    omega
  have hc_pow : c ^ Tt.card ≤ c ^ (A \ Ts).card * c ^ (B - A.card) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hc1 hTt_le_exp
  have hsdiff_le : c ^ (A \ Ts).card ≤ ∏ a ∈ A \ Ts, g a := by
    have h := Finset.prod_le_prod (s := A \ Ts) (fun _ _ => by linarith)
      (fun a ha => hg_small a (Finset.mem_sdiff.mp ha).1)
    simpa only [Finset.prod_const] using h
  have hA_eq : (∏ r ∈ Ts, g r) * (∏ a ∈ A \ Ts, g a) = ∏ a ∈ A, g a := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
  have hprod_Ts_nonneg : 0 ≤ ∏ r ∈ Ts, g r := Finset.prod_nonneg hg_pos_Ts
  have hstep1 : ∏ r ∈ T, g r ≤ (∏ r ∈ Ts, g r) * (c ^ (A \ Ts).card * c ^ (B - A.card)) := by
    rw [← hsplit]
    exact mul_le_mul_of_nonneg_left (hTt_le.trans hc_pow) hprod_Ts_nonneg
  have hstep2 : (∏ r ∈ Ts, g r) * (c ^ (A \ Ts).card * c ^ (B - A.card)) ≤
      ((∏ r ∈ Ts, g r) * (∏ a ∈ A \ Ts, g a)) * c ^ (B - A.card) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsdiff_le hprod_Ts_nonneg)
      (pow_nonneg (by linarith) _)
  rw [hA_eq] at hstep2
  exact h1.trans (hstep1.trans hstep2)

private theorem prod_le_one_bound {T : Finset ℕ} {f : ℕ → ℚ} {c : ℚ}
    (hcard : T.card ≤ 1) (hc1 : 1 ≤ c) (hf : ∀ r ∈ T, f r ≤ c) :
    ∏ r ∈ T, f r ≤ c := by
  rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨x, hx⟩
  by_cases hne : T.Nonempty
  · obtain ⟨r, hr⟩ := hne
    have heq : T = {r} := by
      ext y; simp only [Finset.mem_singleton]
      exact ⟨fun hy => by have := Finset.mem_singleton.mp (hx hy); have := Finset.mem_singleton.mp (hx hr); omega,
        fun h => h ▸ hr⟩
    rw [heq, Finset.prod_singleton]; exact hf r hr
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]; exact hc1

private theorem prod_le_two_bounds {T : Finset ℕ} {f : ℕ → ℚ} {M1 : ℕ} {c1 c2 : ℚ}
    (hcard : T.card ≤ 2) (hc1 : 1 ≤ c1) (hc2 : 1 ≤ c2) (hc21 : c2 ≤ c1)
    (hf_pos : ∀ r ∈ T, 0 ≤ f r)
    (hf1 : ∀ r ∈ T, f r ≤ c1)
    (hf2 : ∀ r ∈ T, r ≠ M1 → f r ≤ c2) :
    ∏ r ∈ T, f r ≤ c1 * c2 := by
  classical
  by_cases hM1 : M1 ∈ T
  · rw [← Finset.mul_prod_erase T f hM1]
    have her_card : (T.erase M1).card ≤ 1 := by rw [Finset.card_erase_of_mem hM1]; omega
    have her_le : ∏ r ∈ T.erase M1, f r ≤ c2 :=
      prod_le_one_bound her_card hc2 fun r hr =>
        hf2 r (Finset.mem_of_mem_erase hr) (Finset.mem_erase.mp hr).1
    exact mul_le_mul (hf1 M1 hM1) her_le
      (Finset.prod_nonneg fun r hr => hf_pos r (Finset.mem_of_mem_erase hr)) (by linarith)
  · have hall2 : ∀ r ∈ T, f r ≤ c2 := fun r hr => hf2 r hr (fun heq => hM1 (heq ▸ hr))
    have hle : ∏ r ∈ T, f r ≤ c2 ^ T.card := by
      simpa only [Finset.prod_const] using Finset.prod_le_prod hf_pos hall2
    have hpow : c2 ^ T.card ≤ c2 ^ 2 := pow_le_pow_right₀ hc2 hcard
    have hsq : c2 ^ 2 ≤ c1 * c2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hc21 (by linarith)
    exact hle.trans (hpow.trans hsq)

end RationalBounds

section ModularAndLTE

private theorem pow2_dvd_sub_one_of_dvd_two_pow_add_one {q j k : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hk : 1 ≤ k) (hd : q ∣ 2 ^ (2 ^ j * k) + 1) :
    2 ^ (j + 1) ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_gt : 2 < q := lt_of_le_of_ne hq.two_le hq2.symm
  have hcast : ((2 ^ (2 ^ j * k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hcast
  have hpow : (2 : ZMod q) ^ (2 ^ j * k) = -1 := eq_neg_of_add_eq_zero_left hcast
  have hneg_ne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2zero : ((2 : ℕ) : ZMod q) = 0 := by
      have : (2 : ZMod q) = 0 := by linear_combination -h
      simpa using this
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by omega)
  have hpow2 : (2 : ZMod q) ^ (2 ^ (j + 1) * k) = 1 := by
    rw [show 2 ^ (j + 1) * k = (2 ^ j * k) * 2 by ring, pow_mul, hpow]
    norm_num
  have h2j_pos : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
  have h2j1_pos : 0 < 2 ^ (j + 1) := Nat.pos_of_ne_zero (by positivity)
  have hprod1_ne0 : 2 ^ j * k ≠ 0 := by positivity
  have hprod2_ne0 : 2 ^ (j + 1) * k ≠ 0 := by positivity
  have hdvd : orderOf (2 : ZMod q) ∣ 2 ^ (j + 1) * k := orderOf_dvd_iff_pow_eq_one.mpr hpow2
  have hndvd : ¬ orderOf (2 : ZMod q) ∣ 2 ^ j * k := fun h =>
    hneg_ne (hpow.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have ho0 : orderOf (2 : ZMod q) ≠ 0 := ne_zero_of_dvd_ne_zero hprod2_ne0 hdvd
  have h2pow_dvd : 2 ^ (j + 1) ∣ orderOf (2 : ZMod q) := by
    by_contra hnot
    have hlt : (orderOf (2 : ZMod q)).factorization 2 < j + 1 := by
      by_contra hge
      exact hnot ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ho0).mpr (by omega))
    have hfac_le : ∀ r : ℕ, (orderOf (2 : ZMod q)).factorization r ≤ (2 ^ j * k).factorization r := by
      intro r
      by_cases hr2 : r = 2
      · subst hr2
        have hgej : j ≤ (2 ^ j * k).factorization 2 :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hprod1_ne0).mp (dvd_mul_right _ _)
        omega
      · have hle := (Nat.factorization_le_iff_dvd ho0 hprod2_ne0).mpr hdvd r
        rw [Nat.factorization_mul h2j1_pos.ne' (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hr2, zero_add] at hle
        rw [Nat.factorization_mul h2j_pos.ne' (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hr2, zero_add]
        exact hle
    exact hndvd ((Nat.factorization_le_iff_dvd ho0 hprod1_ne0).mp hfac_le)
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h2zero : ((2 : ℕ) : ZMod q) = 0 := by simpa using h0
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by omega)
  exact h2pow_dvd.trans (ZMod.orderOf_dvd_card_sub_one h2ne0)

private theorem mod_eight_of_dvd_two_pow_four_dvd {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ha_pos : 1 ≤ a) (h4 : 4 ∣ a) (hd : q ∣ 2 ^ a + 1) : q % 8 = 1 := by
  obtain ⟨k, hk⟩ := h4
  have h4k : a = 2 ^ 2 * k := by omega
  have h8 := pow2_dvd_sub_one_of_dvd_two_pow_add_one (j := 2) hq hq2 (by omega) (h4k ▸ hd)
  have hq2' := hq.two_le
  omega

private theorem five_pow_dvd_four_pow_add_one : ∀ (k m : ℕ), Odd m → 5 ^ k ∣ m →
    5 ^ (k + 1) ∣ 4 ^ m + 1 := by
  intro k
  induction k with
  | zero =>
    intro m hm _
    simpa only [zero_add, pow_one, one_pow] using hm.nat_add_dvd_pow_add_pow 4 1
  | succ k ih =>
    intro m hm h5k1
    have h5m : 5 ∣ m := (dvd_pow_self 5 (Nat.succ_ne_zero k)).trans h5k1
    obtain ⟨u, rfl⟩ := h5m
    have hu_odd : Odd u := by
      rw [Nat.odd_iff] at hm ⊢; omega
    have h5k_u : 5 ^ k ∣ u := by
      rw [pow_succ'] at h5k1
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 5)).mp h5k1
    have hprev : 5 ^ (k + 1) ∣ 4 ^ u + 1 := ih u hu_odd h5k_u
    have h5_prev : 5 ∣ 4 ^ u + 1 := (dvd_pow_self 5 (Nat.succ_ne_zero k)).trans hprev
    have h4u_mod : 4 ^ u % 5 = 4 := by omega
    obtain ⟨t, ht⟩ : ∃ t, 4 ^ u = 5 * t + 4 := ⟨4 ^ u / 5, by omega⟩
    have hfactor : 4 ^ (5 * u) + 1 =
        (4 ^ u + 1) * (5 * (125 * t ^ 4 + 375 * t ^ 3 + 425 * t ^ 2 + 215 * t + 41)) := by
      rw [mul_comm 5 u, pow_mul, ht]
      ring
    rw [hfactor, pow_succ]
    exact mul_dvd_mul hprev (dvd_mul_right 5 _)

private theorem five_pow_dvd_two_pow_add_one {k a : ℕ} (h4 : a % 4 = 2) (h5k : 5 ^ k ∣ a) :
    5 ^ (k + 1) ∣ 2 ^ a + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, a = 2 * m := ⟨a / 2, by omega⟩
  have hm_odd : Odd m := by rw [Nat.odd_iff]; omega
  have h5k_m : 5 ^ k ∣ m := by
    have hcop : Nat.Coprime (5 ^ k) 2 :=
      ((Nat.coprime_primes (by norm_num) Nat.prime_two).mpr (by norm_num)).pow_left k
    exact (Nat.Coprime.dvd_mul_left hcop).mp (hm ▸ h5k)
  have h := five_pow_dvd_four_pow_add_one k m hm_odd h5k_m
  rwa [hm, pow_mul]

private theorem two_pow_even_mod_three {a : ℕ} (ha : Even a) : (2 ^ a + 1) % 3 = 2 := by
  obtain ⟨m, rfl⟩ := ha
  have h : 4 ^ m % 3 = 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
  rw [show m + m = 2 * m by ring, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
  omega

private theorem exists_prime_mod3_eq2_of_mod3_eq2 {N : ℕ} (hN : N % 3 = 2) :
    ∃ p ∈ N.primeFactors, p % 3 = 2 := by
  by_contra h
  push Not at h
  have hN0 : N ≠ 0 := by omega
  have hprod : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := (Nat.prod_factorization_pow_eq_self hN0).symm
  have hall1 : ∀ p ∈ N.primeFactors, p % 3 = 1 := by
    intro p hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have h3n : p % 3 ≠ 0 := fun h0 => by
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h0).trans hpd
      omega
    have := h p hp
    omega
  have hpow1 : ∀ p ∈ N.primeFactors, (p ^ N.factorization p) % 3 = 1 := by
    intro p hp
    have hp1 := hall1 p hp
    induction N.factorization p with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp1]
  have hprod_mod : ∀ s : Finset ℕ, (∀ p ∈ s, (p ^ N.factorization p) % 3 = 1) →
      (∏ p ∈ s, p ^ N.factorization p) % 3 = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha, Nat.mul_mod, hs a (Finset.mem_insert_self a s),
        ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))]
  have hmod1 := hprod_mod N.primeFactors hpow1
  rw [← hprod] at hmod1
  omega

private theorem five_dvd_one_add_pow3_of_mod4_eq2 {e : ℕ} (he : e % 4 = 2) : 5 ∣ 1 + 3 ^ e := by
  obtain ⟨k, hk⟩ : ∃ k, e = 4 * k + 2 := ⟨e / 4, by omega⟩
  have h81 : ∀ n : ℕ, 81 ^ n % 5 = 1 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
  have hmod : (1 + 3 ^ e) % 5 = 0 := by
    rw [hk, pow_add, pow_mul, show (3 : ℕ) ^ 4 = 81 by norm_num, show (3 : ℕ) ^ 2 = 9 by norm_num]
    rw [Nat.add_mod, Nat.mul_mod, h81 k]
  exact Nat.dvd_of_mod_eq_zero hmod

private theorem seven_dvd_one_add_pow3_of_mod6_eq3 {e : ℕ} (he : e % 6 = 3) : 7 ∣ 1 + 3 ^ e := by
  obtain ⟨k, hk⟩ : ∃ k, e = 6 * k + 3 := ⟨e / 6, by omega⟩
  have h729 : ∀ n : ℕ, 729 ^ n % 7 = 1 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
  have hmod : (1 + 3 ^ e) % 7 = 0 := by
    rw [hk, pow_add, pow_mul, show (3 : ℕ) ^ 6 = 729 by norm_num, show (3 : ℕ) ^ 3 = 27 by norm_num]
    rw [Nat.add_mod, Nat.mul_mod, h729 k]
  exact Nat.dvd_of_mod_eq_zero hmod

private theorem prime_mod3_cases {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : 3 ∣ r + 1) :
    r = 5 ∨ r = 11 ∨ r = 17 ∨ r = 23 ∨ r = 29 ∨ r = 41 ∨ 47 ≤ r := by
  by_contra hlt
  push Not at hlt
  obtain ⟨h5, h11, h17, h23, h29, h41, hlt47⟩ := hlt
  interval_cases r <;>
    first | exact hr2 rfl | exact h5 rfl | exact h11 rfl | exact h17 rfl |
            exact h23 rfl | exact h29 rfl | exact h41 rfl | omega | norm_num at hr

end ModularAndLTE

section BalanceAndChildBounds

private theorem two_dvd_succ_of_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ p + 1 := by
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h hp2
  · omega

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 := two_dvd_succ_of_prime_ne_two hp hp2
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

private theorem child_cases_self {N d : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N)
    (hd : d.Prime) (hd2 : d ≠ 2) (hdN : d ∣ N)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ N → d ≤ r) :
    (∃ i, N = d * 2 ^ i) ∨ 2 * d * d ≤ N := by
  obtain ⟨k, rfl⟩ := hdN
  have hk0 : k ≠ 0 := by rintro rfl; simp at hN0
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  by_cases ho1 : k / 2 ^ k.factorization 2 = 1
  · left
    refine ⟨k.factorization 2, ?_⟩
    rw [ho1, mul_one] at hmul
    rw [hmul]
  · right
    have hq := Nat.minFac_prime ho1
    have hqo : (k / 2 ^ k.factorization 2).minFac ∣ k / 2 ^ k.factorization 2 := Nat.minFac_dvd _
    have hodd : ¬ 2 ∣ k / 2 ^ k.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hq2 : (k / 2 ^ k.factorization 2).minFac ≠ 2 := fun h => by
      have h' := hqo; rw [h] at h'; exact hodd h'
    have hok : k / 2 ^ k.factorization 2 ∣ k := Dvd.intro_left _ hmul
    have hopos : 0 < k / 2 ^ k.factorization 2 :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hk0 hmul.symm
    have hdq : d ≤ (k / 2 ^ k.factorization 2).minFac :=
      hmin _ hq hq2 ((hqo.trans hok).mul_left d)
    have hdo : d ≤ k / 2 ^ k.factorization 2 := hdq.trans (Nat.minFac_le hopos)
    have hcop2d : Nat.Coprime 2 d := (Nat.coprime_primes Nat.prime_two hd).mpr (Ne.symm hd2)
    have h2k : 2 ∣ k := (Nat.Coprime.dvd_mul_left hcop2d).mp hN
    have hcop : Nat.Coprime 2 (k / 2 ^ k.factorization 2) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h2o : 2 * (k / 2 ^ k.factorization 2) ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2k hok)
    calc 2 * d * d = d * (2 * d) := by ring
      _ ≤ d * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdo)
      _ ≤ d * k := Nat.mul_le_mul_left _ h2o

private theorem R7_basic {p : ℕ} (hp : p.Prime) (h7 : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h49 : ¬ 7 ^ 2 ∣ p + 1) (hne : p ≠ 13) : 181 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  have h14 : 14 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h14
  have hj13 : j < 13 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 14 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

private theorem R13_basic {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 13 ≤ r) : 103 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R31_no61 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (hne : p ≠ 61)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r) : 991 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi5 : i < 5 := by
      by_contra hc; have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> first | exact hne rfl | norm_num at hp
  · omega

private theorem R61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 61 ≤ r) : 487 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 127 ≤ r) : 32257 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 8 := by
      by_contra hc; have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R23 {p : ℕ} (hp : p.Prime) (hd : 23 ∣ p + 1)
    (hmin : ∀ d' : ℕ, d'.Prime → d' ≠ 2 → d' ∣ p + 1 → 23 ≤ d') : 367 ≤ p := by
  have h2 := two_dvd_succ_of_prime_ne_two hp (by intro h; subst h; omega)
  have h46 : 46 ∣ p + 1 :=
    ((Nat.coprime_primes Nat.prime_two (by norm_num)).mpr (by norm_num)).mul_dvd_of_dvd_of_dvd h2 hd
  obtain ⟨k, hk⟩ := h46
  by_contra hlt
  have hk8 : k < 8 := by omega
  have hkpos : 0 < k := by
    by_contra h0; have : k = 0 := by omega
    rw [this, mul_zero] at hk; omega
  interval_cases k
  · have : 3 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
  · have : 7 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
  · have : 3 ∣ p + 1 := by omega
    have := hmin 3 (by norm_num) (by norm_num) this; omega
  · have : 3 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this; omega
  · have : 5 ∣ p + 1 := by omega
    have := hmin 5 (by norm_num) (by norm_num) this; omega
  · have : 3 ∣ p + 1 := by omega
    have := hmin 3 (by norm_num) (by norm_num) this; omega
  · have : 7 ∣ p + 1 := by omega
    have := hmin 7 (by norm_num) (by norm_num) this; omega

private theorem no_sq_dvd_lhs3 {a e r : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hbal : (2 ^ a + 1) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * 3 ^ e * ∏ p ∈ S, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) :
    ¬ r ^ 2 ∣ (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ S, (1 + p) := by
  intro hd
  rw [hbal] at hd
  have hcop2 : Nat.Coprime (r ^ 2) (2 ^ (a + 1)) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow _ _
  have hcop3 : Nat.Coprime (r ^ 2) (3 ^ e) :=
    ((Nat.coprime_primes hr (by norm_num)).mpr hr3).pow _ _
  have hdS : r ^ 2 ∣ ∏ p ∈ S, p := (hcop2.mul_right hcop3).dvd_of_dvd_mul_left hd
  have hrS : r ∈ S := by
    have hr_dvd : r ∣ ∏ p ∈ S, p := (dvd_pow_self r (by norm_num : 2 ≠ 0)).trans hdS
    obtain ⟨p, hpS, hrp⟩ := (hr.prime.dvd_finsetProd_iff (g := fun x => x)).mp hr_dvd
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hS p hpS).1).mp hrp]
  have hsplit : ∏ p ∈ S, p = r * ∏ p ∈ S.erase r, p := (Finset.mul_prod_erase S (fun x => x) hrS).symm
  rw [hsplit, pow_two] at hdS
  have hd_er : r ∣ ∏ p ∈ S.erase r, p := (Nat.mul_dvd_mul_iff_left hr.pos).mp hdS
  obtain ⟨p, hp_er, hrp⟩ := (hr.prime.dvd_finsetProd_iff (g := fun x => x)).mp hd_er
  have hpne : p ≠ r := (Finset.mem_erase.mp hp_er).1
  exact hpne ((Nat.prime_dvd_prime_iff_eq hr (hS p (Finset.mem_of_mem_erase hp_er)).1).mp hrp).symm

private theorem no_sq_dvd_shift3 {a e r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ 3)
    (hbal : (2 ^ a + 1) * (1 + 3 ^ e) * (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * 3 ^ e * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hp : p ∈ S) : ¬ r ^ 2 ∣ p + 1 := by
  intro hd
  apply no_sq_dvd_lhs3 hS hbal hr hr2 hr3
  have hd1 : r ^ 2 ∣ 1 + p := by rwa [add_comm] at hd
  exact dvd_mul_of_dvd_right (hd1.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)) _

private theorem mem_S_of_dvd_lhs3 {a e r : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hbal : (2 ^ a + 1) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * 3 ^ e * ∏ p ∈ S, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ S, (1 + p)) : r ∈ S := by
  rw [hbal] at hd
  have hcop2 : Nat.Coprime r (2 ^ (a + 1)) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right _
  have hcop3 : Nat.Coprime r (3 ^ e) :=
    ((Nat.coprime_primes hr (by norm_num)).mpr hr3).pow_right _
  have hdS : r ∣ ∏ p ∈ S, p := (hcop2.mul_right hcop3).dvd_of_dvd_mul_left hd
  obtain ⟨p, hpS, hrp⟩ := (hr.prime.dvd_finsetProd_iff (g := fun x => x)).mp hdS
  rwa [(Nat.prime_dvd_prime_iff_eq hr (hS p hpS).1).mp hrp]

private theorem child_mem_S3 {a e r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ 3)
    (hbal : (2 ^ a + 1) * (1 + 3 ^ e) * (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * 3 ^ e * ∏ x ∈ S, x)
    (hp : p ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hd : r ∣ p + 1) : r ∈ S :=
  mem_S_of_dvd_lhs3 hS hbal hr hr2 hr3
    (dvd_mul_of_dvd_right ((by rwa [add_comm] at hd : r ∣ 1 + p).trans
      (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)) _)

private theorem child_inj3 {a e r p p' : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ 3)
    (hbal : (2 ^ a + 1) * (1 + 3 ^ e) * (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * 3 ^ e * ∏ x ∈ S, x)
    (hp : p ∈ S) (hp' : p' ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ p + 1) (hd' : r ∣ p' + 1) : p = p' := by
  by_contra hne
  apply no_sq_dvd_lhs3 hS hbal hr hr2 hr3
  have hsub : ({p, p'} : Finset ℕ) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hprod : r ^ 2 ∣ ∏ x ∈ ({p, p'} : Finset ℕ), (1 + x) := by
    rw [Finset.prod_pair hne, pow_two]
    exact mul_dvd_mul (by rwa [add_comm] at hd) (by rwa [add_comm] at hd')
  exact dvd_mul_of_dvd_right (hprod.trans (Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x) hsub)) _

private theorem seed_disjoint_child3 {a e r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ 3)
    (hbal : (2 ^ a + 1) * (1 + 3 ^ e) * (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * 3 ^ e * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hseed : r ∣ 2 ^ a + 1) (hp : p ∈ S) :
    ¬ r ∣ p + 1 := by
  intro hd
  apply no_sq_dvd_lhs3 hS hbal hr hr2 hr3
  have h1 : r ∣ (2 ^ a + 1) * (1 + 3 ^ e) := dvd_mul_of_dvd_left hseed _
  have h2 : r ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  rw [pow_two]
  exact mul_dvd_mul h1 h2

private theorem core_disjoint_child3 {a e r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ 3)
    (hbal : (2 ^ a + 1) * (1 + 3 ^ e) * (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * 3 ^ e * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hcore : r ∣ 1 + 3 ^ e) (hp : p ∈ S) :
    ¬ r ∣ p + 1 := by
  intro hd
  apply no_sq_dvd_lhs3 hS hbal hr hr2 hr3
  have h1 : r ∣ (2 ^ a + 1) * (1 + 3 ^ e) := dvd_mul_of_dvd_right hcore _
  have h2 : r ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  rw [pow_two]
  exact mul_dvd_mul h1 h2

private theorem sum_fac3_le_e {a e : ℕ} {S Lc : Finset ℕ}
    (hLc_sub : Lc ⊆ S) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hbal : (2 ^ a + 1) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * 3 ^ e * ∏ p ∈ S, p) :
    ∑ r ∈ Lc, (r + 1).factorization 3 ≤ e := by
  have hdvd_shift : 3 ^ (∑ r ∈ Lc, (r + 1).factorization 3) ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    have h1 : ∏ r ∈ Lc, 3 ^ (r + 1).factorization 3 ∣ ∏ r ∈ Lc, (1 + r) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun r _ => by
        rw [add_comm 1 r]
        exact ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr le_rfl
    exact h1.trans (Finset.prod_dvd_prod_of_subset Lc S (fun p => 1 + p) hLc_sub)
  have hdvd_lhs : 3 ^ (∑ r ∈ Lc, (r + 1).factorization 3) ∣ 2 ^ (a + 1) * 3 ^ e * ∏ p ∈ S, p := by
    rw [← hbal]; exact dvd_mul_of_dvd_right hdvd_shift _
  have hcop2 : Nat.Coprime (3 ^ (∑ r ∈ Lc, (r + 1).factorization 3)) (2 ^ (a + 1)) :=
    ((Nat.coprime_primes (by norm_num) Nat.prime_two).mpr (by norm_num)).pow _ _
  have hcopS : Nat.Coprime (3 ^ (∑ r ∈ Lc, (r + 1).factorization 3)) (∏ p ∈ S, p) :=
    Nat.Coprime.pow_left _ (Nat.coprime_prod_right_iff.mpr fun p hp =>
      (Nat.coprime_primes (by norm_num) (hS p hp).1).mpr (hS p hp).2.2.symm)
  have hrearr : 2 ^ (a + 1) * 3 ^ e * ∏ p ∈ S, p = 3 ^ e * (2 ^ (a + 1) * ∏ p ∈ S, p) := by ring
  rw [hrearr] at hdvd_lhs
  have h3pow : 3 ^ (∑ r ∈ Lc, (r + 1).factorization 3) ∣ 3 ^ e :=
    (hcop2.mul_right hcopS).dvd_of_dvd_mul_right hdvd_lhs
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 3)).mp h3pow

private theorem card_le_of_sum_fac3 {Lc : Finset ℕ} {B : ℕ}
    (h3 : ∀ r ∈ Lc, 3 ∣ r + 1) (hsum : ∑ r ∈ Lc, (r + 1).factorization 3 ≤ B) :
    Lc.card ≤ B := by
  have h1 : ∀ r ∈ Lc, 1 ≤ (r + 1).factorization 3 := fun r hr =>
    ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mp
      (by simpa only [pow_one] using h3 r hr)
  have hle : Lc.card ≤ ∑ r ∈ Lc, (r + 1).factorization 3 := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using Finset.sum_le_sum h1
  exact hle.trans hsum

private theorem prod_eq_17_of_sum2 {T : Finset ℕ} {f : ℕ → ℚ}
    (h17 : 17 ∈ T) (h3 : ∀ r ∈ T, 3 ∣ r + 1)
    (hsum : ∑ r ∈ T, (r + 1).factorization 3 ≤ 2) :
    ∏ r ∈ T, f r = f 17 := by
  classical
  have hsum_er : ∑ r ∈ T.erase 17, (r + 1).factorization 3 = 0 := by
    rw [← Finset.add_sum_erase T _ h17] at hsum
    have h2 : 2 ≤ (17 + 1).factorization 3 :=
      ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
    omega
  have hcard0 : (T.erase 17).card = 0 := by
    have := card_le_of_sum_fac3 (fun r hr => h3 r (Finset.mem_of_mem_erase hr)) (le_of_eq hsum_er)
    omega
  rw [← Finset.mul_prod_erase T f h17, Finset.card_eq_zero.mp hcard0, Finset.prod_empty, mul_one]

private theorem balance_rat3 {a e : ℕ} {S : Finset ℕ}
    (hpos : ∀ p ∈ S, 0 < p)
    (hbal : (2 ^ a + 1) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * 3 ^ e * ∏ p ∈ S, p) :
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (3 : ℚ) ^ e) * (∏ p ∈ S, (1 + 1 / (p : ℚ))) = 2 := by
  have hbalQ : (((2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ S, (1 + p) : ℕ) : ℚ) =
      ((2 ^ (a + 1) * 3 ^ e * ∏ p ∈ S, p : ℕ) : ℚ) := congrArg (fun n : ℕ => (n : ℚ)) hbal
  push_cast at hbalQ
  have hPpos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hSrat : ∏ p ∈ S, (1 + 1 / (p : ℚ)) = (∏ p ∈ S, (1 + (p : ℚ))) / (∏ p ∈ S, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    field_simp; ring
  have h2ne : (2 : ℚ) ^ a ≠ 0 := by positivity
  have h3ne : (3 : ℚ) ^ e ≠ 0 := by positivity
  have hPne : (∏ p ∈ S, (p : ℚ)) ≠ 0 := hPpos.ne'
  rw [hSrat, show 1 + 1 / (2 : ℚ) ^ a = ((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a by field_simp,
    show 1 + 1 / (3 : ℚ) ^ e = (1 + (3 : ℚ) ^ e) / (3 : ℚ) ^ e by field_simp; ring]
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_iff (mul_ne_zero (mul_ne_zero h2ne h3ne) hPne)]
  calc (((2 : ℚ) ^ a + 1) * (1 + (3 : ℚ) ^ e)) * ∏ p ∈ S, (1 + (p : ℚ))
      = 2 ^ (a + 1) * 3 ^ e * ∏ p ∈ S, (p : ℚ) := hbalQ
    _ = 2 * ((2 : ℚ) ^ a * (3 : ℚ) ^ e * ∏ p ∈ S, (p : ℚ)) := by rw [pow_succ]; ring

private theorem setup_pow3 {e a : ℕ} {S : Finset ℕ} (he3 : 3 ≤ e) (ha1 : 1 ≤ a)
    (hSprime : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * 3 ^ e)
    (hbal : (∏ p ∈ (2 ^ a * 3 ^ e).primeFactors, (1 + p ^ (2 ^ a * 3 ^ e).factorization p)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * 3 ^ e)) * ∏ p ∈ S, p) :
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
    (2 ^ a + 1) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * 3 ^ e * ∏ p ∈ S, p := by
  have hS' : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := fun p hp => by
    obtain ⟨hpp, hpnd⟩ := hSprime p hp
    refine ⟨hpp,
      fun h2 => by subst h2; exact hpnd (dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.ne_of_gt ha1)) _),
      fun h3 => by subst h3; exact hpnd (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _)⟩
  have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2.u_eq_mul_of_prime_pow
    ha1 (by norm_num : Nat.Prime 3) (by norm_num) (by omega : 1 ≤ e)
  dsimp only at hu
  rw [hu, show 2 * (2 ^ a * 3 ^ e) = 2 ^ (a + 1) * 3 ^ e by ring] at hbal
  exact ⟨hS', hbal⟩

private theorem card_le_of_lt20 {e a : ℕ} {S : Finset ℕ} (he1 : 1 ≤ e) (ha1 : 1 ≤ a) (ha20 : ¬ 20 ≤ a)
    (hSsub : S ⊆ Finset.Icc 3 (∏ p ∈ (2 ^ a * 3 ^ e).primeFactors, (1 + p ^ (2 ^ a * 3 ^ e).factorization p))) :
    (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ (2 ^ 20 + 1) * (1 + 3 ^ e) := by
  have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2.u_eq_mul_of_prime_pow
    ha1 (by norm_num : Nat.Prime 3) (by norm_num) he1
  dsimp only at hu
  have h1 := Finset.card_filter_le S (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)
  have h2 := Finset.card_le_card hSsub
  rw [Nat.card_Icc, hu] at h2
  have hpow : 2 ^ a ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul : (2 ^ a + 1) * (1 + 3 ^ e) ≤ (2 ^ 20 + 1) * (1 + 3 ^ e) := Nat.mul_le_mul_right _ (by omega)
  omega

end BalanceAndChildBounds

section UnifiedPow3Graham

private theorem graham_pow3 {a e : ℕ} {S : Finset ℕ} (ha20 : 20 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hbal : (2 ^ a + 1) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * 3 ^ e * ∏ p ∈ S, p) :
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (3 : ℚ) ^ e) *
      ((if 7 ∉ S then (1 : ℚ) else if 7 ∣ 1 + 3 ^ e then 8 / 7 else if 13 ∉ S then 52 / 45 else 64 / 51) *
        (256 / 243) * (127 / 126) * (2048 / 2047)) *
      ∏ r ∈ S.filter (fun r => 3 ∣ r + 1),
        (if r ∣ 2 ^ a + 1 ∨ r ∣ 1 + 3 ^ e then 1 + 1 / (r : ℚ)
         else if r = 23 then 64 / 61
         else 2 * ((r : ℚ) + 1) / (2 * (r : ℚ) - 1)) := by
  classical
  obtain ⟨g, hg⟩ := exists_minOddFac
  let β : ℕ → ℚ := fun p =>
    if p = 7 then (if 7 ∉ S then 1 else if 7 ∣ 1 + 3 ^ e then 8 / 7 else if 13 ∉ S then 52 / 45 else 64 / 51)
    else if p = 13 then 14 / 13 * (104 / 102)
    else if p = 31 then 256 / 243
    else if p = 61 then 62 / 61 * (488 / 486)
    else if p = 127 then 127 / 126
    else if 3 ∣ p + 1 then
      (if p ∣ 2 ^ a + 1 ∨ p ∣ 1 + 3 ^ e then 1 + 1 / (p : ℚ)
       else if p = 23 then 64 / 61
       else 2 * ((p : ℚ) + 1) / (2 * (p : ℚ) - 1))
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b7 : β 7 = if 7 ∉ S then 1 else if 7 ∣ 1 + 3 ^ e then 8 / 7 else if 13 ∉ S then 52 / 45 else 64 / 51 := by simp [β]
  have b13 : β 13 = 14 / 13 * (104 / 102) := by simp [β]
  have b31 : β 31 = 256 / 243 := by simp [β]
  have b61 : β 61 = 62 / 61 * (488 / 486) := by simp [β]
  have b127 : β 127 = 127 / 126 := by simp [β]
  have bmod3 : ∀ p, 3 ∣ p + 1 →
      β p = if p ∣ 2 ^ a + 1 ∨ p ∣ 1 + 3 ^ e then 1 + 1 / (p : ℚ)
            else if p = 23 then 64 / 61
            else 2 * ((p : ℚ) + 1) / (2 * (p : ℚ) - 1) := fun p h3p => by
    have e7 : p ≠ 7 := by omega
    have e13 : p ≠ 13 := by omega
    have e31 : p ≠ 31 := by omega
    have e61 : p ≠ 61 := by omega
    have e127 : p ≠ 127 := by omega
    dsimp [β]
    rw [if_neg e7, if_neg e13, if_neg e31, if_neg e61, if_neg e127, if_pos h3p]
  have bgen : ∀ d, d ≠ 7 → d ≠ 13 → d ≠ 31 → d ≠ 61 → d ≠ 127 → ¬ 3 ∣ d + 1 →
      β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e7 e13 e31 e61 e127 hn3 => by
    dsimp [β]
    rw [if_neg e7, if_neg e13, if_neg e31, if_neg e61, if_neg e127, if_neg hn3]
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e7 : p = 7
    · subst e7; rw [b7, if_neg (not_not.mpr hp)]; split_ifs <;> norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e61 : p = 61
    · subst e61; rw [b61]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    by_cases h3p : 3 ∣ p + 1
    · rw [bmod3 p h3p]
      by_cases hzc : p ∣ 2 ^ a + 1 ∨ p ∣ 1 + 3 ^ e
      · rw [if_pos hzc]; exact ⟨le_refl _, one_add_le_B (hS p hp).1.two_le⟩
      · rw [if_neg hzc]
        by_cases e23 : p = 23
        · subst e23; rw [if_pos (rfl : (23 : ℕ) = 23)]; norm_num
        · rw [if_neg e23]; exact one_step_bounds (hS p hp).1.two_le
    · rw [bgen p e7 e13 e31 e61 e127 h3p]
      exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  have hstep : ∀ p ∈ S, ∀ d ∈ S, d ∣ p + 1 →
      (∀ d' : ℕ, d'.Prime → d' ≠ 2 → d' ∣ p + 1 → d ≤ d') →
      (1 + 1 / (d : ℚ)) * β p ≤ β d := by
    intro p hp d hdS hd hmin
    by_cases e7 : d = 7
    · subst e7
      rw [b7, if_neg (not_not.mpr hdS)]
      by_cases h7c : 7 ∣ 1 + 3 ^ e
      · exact absurd hd (core_disjoint_child3 hS hbal (by norm_num) (by norm_num) (by norm_num) h7c hp)
      · rw [if_neg h7c]
        by_cases hp13 : p = 13
        · subst hp13
          rw [if_neg (not_not.mpr hp), b13]; norm_num
        · have hge := R7_basic (hS p hp).1 hd
            (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
            (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
            (no_sq_dvd_shift3 hS hbal (by norm_num) (by norm_num) (by norm_num) hp) hp13
          have h52 : (1 + 1 / ((7 : ℕ) : ℚ)) * β p ≤ 52 / 45 :=
            step_ge (t := 181) (by norm_num) hge (hB p hp).2 (by norm_num)
          exact h52.trans (by split_ifs <;> norm_num)
    by_cases e13 : d = 13
    · subst e13; rw [b13]
      exact step_ge (t := 103) (by norm_num) (R13_basic (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
    by_cases e31 : d = 31
    · subst e31; rw [b31]
      by_cases hp61 : p = 61
      · subst hp61; rw [b61]; norm_num
      · exact step_ge (t := 991) (by norm_num) (R31_no61 (hS p hp).1 hd hp61 hmin) (hB p hp).2 (by norm_num)
    by_cases e61 : d = 61
    · subst e61; rw [b61]
      exact step_ge (t := 487) (by norm_num) (R61 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
    by_cases e127 : d = 127
    · subst e127; rw [b127]
      exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
    by_cases h3d : 3 ∣ d + 1
    · rw [bmod3 d h3d]
      by_cases hzc : d ∣ 2 ^ a + 1 ∨ d ∣ 1 + 3 ^ e
      · rcases hzc with hseed | hcore
        · exact absurd hd (seed_disjoint_child3 hS hbal (hS d hdS).1 (hS d hdS).2.1 (hS d hdS).2.2 hseed hp)
        · exact absurd hd (core_disjoint_child3 hS hbal (hS d hdS).1 (hS d hdS).2.1 (hS d hdS).2.2 hcore hp)
      · rw [if_neg hzc]
        by_cases e23 : d = 23
        · subst e23; rw [if_pos (rfl : (23 : ℕ) = 23)]
          exact step_ge (t := 367) (by norm_num) (R23 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
        · rw [if_neg e23]
          have hd5 : 5 ≤ d := by
            have := (hS d hdS).1.two_le; have := (hS d hdS).2.1; have := (hS d hdS).2.2; omega
          have hp2 := two_dvd_succ_of_prime_ne_two (hS p hp).1 (hS p hp).2.1
          have hcop2d : Nat.Coprime 2 d :=
            (Nat.coprime_primes Nat.prime_two (hS d hdS).1).mpr (hS d hdS).2.1.symm
          obtain ⟨k, hk⟩ := hcop2d.mul_dvd_of_dvd_of_dvd hp2 hd
          have hk2 : 2 ≤ k := by
            by_contra hlt
            have hk1 : k = 1 := by
              have : 0 < p + 1 := Nat.succ_pos p
              have : k ≠ 0 := fun h0 => by rw [h0, mul_zero] at hk; omega
              omega
            rw [hk1, mul_one] at hk
            have hp_eq : p = 2 * d - 1 := by omega
            have h3p : 3 ∣ p := by omega
            have hp3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) (hS p hp).1).mp h3p).symm
            exact (hS p hp).2.2 hp3
          have h4d_add : 4 * d ≤ p + 1 := by nlinarith
          have h4d : 4 * d - 1 ≤ p := by omega
          have hB_le : β p ≤ ((4 * d - 1 : ℕ) + 1 : ℚ) / (((4 * d - 1 : ℕ) : ℚ) - 1) :=
            (hB p hp).2.trans (B_anti (by omega) h4d)
          have hd' : (5 : ℚ) ≤ d := by exact_mod_cast hd5
          have hcast : ((4 * d - 1 : ℕ) : ℚ) = 4 * (d : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl
          rw [hcast] at hB_le
          have hd0 : (d : ℚ) ≠ 0 := by linarith
          have hden1 : 4 * (d : ℚ) - 1 - 1 ≠ 0 := by linarith
          have hden2 : 2 * (d : ℚ) - 1 ≠ 0 := by linarith
          have hsimp : (1 + 1 / (d : ℚ)) * ((4 * (d : ℚ) - 1 + 1) / (4 * (d : ℚ) - 1 - 1)) =
              2 * ((d : ℚ) + 1) / (2 * (d : ℚ) - 1) := by
            rw [one_add_div hd0, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hd0 hden1) hden2]; ring
          exact (mul_le_mul_of_nonneg_left hB_le (by positivity)).trans (le_of_eq hsimp)
    · rw [bgen d e7 e13 e31 e61 e127 h3d]
      exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans
        (B_step (hS d hdS).1.two_le (two_mul_le (hS d hdS).1 (hS d hdS).2.1 (hS p hp).1 (hS p hp).2.1 hd))
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hβpos : ∀ p ∈ S, 0 < β p := fun p hp => by
    have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ S, g p ∈ S → g p ≠ 1 := fun p _ h h1 => by
    have := (hS _ h).1; rw [h1] at this; exact Nat.not_prime_one this
  have hpath := path_bound g β S.card S rfl hpos
    (fun p hp hgS => by
      have hc' := (hg p).2.2.1 (hg1 p hp hgS)
      have h2 := two_mul_le hc'.1 hc'.2 (hS p hp).1 (hS p hp).2.1 (hg p).1
      have := hc'.1.two_le; omega)
    (fun p hp p' hp' hgS heq => by
      have hc' := (hg p).2.2.1 (hg1 p hp hgS)
      exact child_inj3 hS hbal hp hp' hc'.1 hc'.2 (hS _ hgS).2.2 (hg p).1 (heq ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp hgS => hstep p hp (g p) hgS (hg p).1 (hg p).2.2.2)
  set L := S.filter (fun r => g r ∉ S)
  have hLP : ∀ r ∈ L, r ∈ S := fun r hr => (Finset.mem_filter.mp hr).1
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not L (fun r => g r = 1) β
  set LM := L.filter (fun r => g r = 1)
  set Lc := L.filter (fun r => ¬ g r = 1)
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not LM (fun r => r < 8191) β
  have h1β : 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 := by
    rw [b7, b31, b127]; refine ⟨?_, by norm_num, by norm_num⟩; split_ifs <;> norm_num
  have hLM_small : ∏ r ∈ LM.filter (fun r => r < 8191), β r ≤ β 7 * β 31 * β 127 := by
    have hsub : LM.filter (fun r => r < 8191) ⊆ ({7, 31, 127} : Finset ℕ) := by
      intro r hr
      obtain ⟨hrLM, hlt⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrL, hg1r⟩ := Finset.mem_filter.mp hrLM
      obtain ⟨k, hk⟩ := (hg r).2.1 hg1r
      have hms := mersenne_small (hS r (hLP r hrL)).1 hk hlt
      rcases hms with rfl | rfl | rfl | rfl
      · exact absurd rfl (hS 3 (hLP 3 hrL)).2.2
      · simp
      · simp
      · simp
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hβpos i (hLP i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)).le)
      (fun i hi _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact h1β.1
        · exact h1β.2.1
        · exact h1β.2.2)
    have eprod : ∏ r ∈ ({7, 31, 127} : Finset ℕ), β r = β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; ring
    rwa [eprod] at h
  have hLM_tail : ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r ≤ 2048 / 2047 := by
    have hmemT : ∀ r ∈ LM.filter (fun r => ¬ r < 8191), r ∈ LM ∧ 8191 ≤ r := fun r hr => by
      obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp hr; exact ⟨h1', by omega⟩
    have hle : ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r ≤
        ∏ r ∈ LM.filter (fun r => ¬ r < 8191), (((r : ℚ) + 1) / ((r : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun r hr => (hβpos r (hLP r (Finset.mem_filter.mp (hmemT r hr).1).1)).le)
        (fun r hr => (hB r (hLP r (Finset.mem_filter.mp (hmemT r hr).1).1)).2)
    have htb := tail_bound _ _ 8191 rfl (by norm_num) (fun r hr => (hmemT r hr).2)
      (fun r hr r' hr' hlt => by
        obtain ⟨k, hk⟩ := (hg r).2.1 (Finset.mem_filter.mp (hmemT r hr).1).2
        obtain ⟨k', hk'⟩ := (hg r').2.1 (Finset.mem_filter.mp (hmemT r' hr').1).2
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this; omega)
    exact hle.trans (htb.trans (by norm_num))
  have hMpos : (0 : ℚ) ≤ β 7 * β 31 * β 127 := by
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1β.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1β.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1β.2.2]
    positivity
  have hLM_prod : ∏ r ∈ LM, β r ≤ β 7 * β 31 * β 127 * (2048 / 2047) := by
    rw [← hsplit2]
    exact mul_le_mul hLM_small hLM_tail
      (Finset.prod_nonneg fun r hr => (hβpos r (hLP r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)).le)
      hMpos
  have hLc_eq : Lc = S.filter (fun r => 3 ∣ r + 1) := by
    ext r
    simp only [Lc, L, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hrS, hgnS⟩, hgne1⟩
      have hc' := (hg r).2.2.1 hgne1
      have hg3 : g r = 3 := by
        by_contra hne3
        exact hgnS (child_mem_S3 hS hbal hrS hc'.1 hc'.2 hne3 (hg r).1)
      exact ⟨hrS, hg3 ▸ (hg r).1⟩
    · rintro ⟨hrS, h3r⟩
      have hle3 : g r ≤ 3 := (hg r).2.2.2 3 (by norm_num) (by norm_num) h3r
      have hgne1 : g r ≠ 1 := fun h1 => by
        obtain ⟨k, hk⟩ := (hg r).2.1 h1
        have hmod : 2 ^ k % 3 = 0 := by omega
        have hnot3 : ¬ 3 ∣ 2 ^ k := fun hd => by
          have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 3) hd; omega
        exact hnot3 (Nat.dvd_of_mod_eq_zero hmod)
      have hc' := (hg r).2.2.1 hgne1
      have hg3 : g r = 3 := by have := hc'.1.two_le; have := hc'.2; omega
      exact ⟨⟨hrS, fun h3S => (hS 3 (hg3 ▸ h3S)).2.2 rfl⟩, hgne1⟩
  have hLc_prod : ∏ r ∈ Lc, β r =
      ∏ r ∈ S.filter (fun r => 3 ∣ r + 1),
        (if r ∣ 2 ^ a + 1 ∨ r ∣ 1 + 3 ^ e then 1 + 1 / (r : ℚ)
         else if r = 23 then 64 / 61
         else 2 * ((r : ℚ) + 1) / (2 * (r : ℚ) - 1)) := by
    rw [hLc_eq]
    exact Finset.prod_congr rfl fun r hr => bmod3 r (Finset.mem_filter.mp hr).2
  have hS_bound : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤
      (β 7 * β 31 * β 127 * (2048 / 2047)) *
        ∏ r ∈ S.filter (fun r => 3 ∣ r + 1),
          (if r ∣ 2 ^ a + 1 ∨ r ∣ 1 + 3 ^ e then 1 + 1 / (r : ℚ)
           else if r = 23 then 64 / 61
           else 2 * ((r : ℚ) + 1) / (2 * (r : ℚ) - 1)) := by
    refine hpath.trans ?_
    rw [← hsplit1, ← hLc_prod]
    exact mul_le_mul hLM_prod (le_refl _)
      (Finset.prod_nonneg fun r hr => (hβpos r (hLP r (Finset.mem_filter.mp hr).1)).le)
      (by positivity)
  have hEqQ := balance_rat3 hpos hbal
  have hT2 : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 20 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha20
    linarith [one_div_le_one_div_of_le (by positivity) h2]
  have hfinal : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (3 : ℚ) ^ e) *
      ((β 7 * β 31 * β 127 * (2048 / 2047)) *
        ∏ r ∈ S.filter (fun r => 3 ∣ r + 1),
          (if r ∣ 2 ^ a + 1 ∨ r ∣ 1 + 3 ^ e then 1 + 1 / (r : ℚ)
           else if r = 23 then 64 / 61
           else 2 * ((r : ℚ) + 1) / (2 * (r : ℚ) - 1))) := by
    calc (2 : ℚ)
        = (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (3 : ℚ) ^ e) * ∏ p ∈ S, (1 + 1 / (p : ℚ)) := hEqQ.symm
      _ ≤ (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (3 : ℚ) ^ e) *
            ((β 7 * β 31 * β 127 * (2048 / 2047)) *
              ∏ r ∈ S.filter (fun r => 3 ∣ r + 1),
                (if r ∣ 2 ^ a + 1 ∨ r ∣ 1 + 3 ^ e then 1 + 1 / (r : ℚ)
                 else if r = 23 then 64 / 61
                 else 2 * ((r : ℚ) + 1) / (2 * (r : ℚ) - 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hT2 (by positivity)) hS_bound
            (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  rw [b7, b31, b127, ← mul_assoc] at hfinal
  exact hfinal

private theorem leaf_factor_le {a e r : ℕ} (hr2 : 2 ≤ r) :
    (if r ∣ 2 ^ a + 1 ∨ r ∣ 1 + 3 ^ e then 1 + 1 / (r : ℚ)
     else if r = 23 then 64 / 61
     else 2 * ((r : ℚ) + 1) / (2 * (r : ℚ) - 1)) ≤
    2 * ((r : ℚ) + 1) / (2 * (r : ℚ) - 1) := by
  split_ifs with h1 h2
  · exact (one_step_bounds hr2).1
  · subst h2; norm_num
  · exact le_refl _

private theorem leaf_factor_nonneg {a e r : ℕ} (hr2 : 2 ≤ r) :
    (0 : ℚ) ≤
    (if r ∣ 2 ^ a + 1 ∨ r ∣ 1 + 3 ^ e then 1 + 1 / (r : ℚ)
     else if r = 23 then 64 / 61
     else 2 * ((r : ℚ) + 1) / (2 * (r : ℚ) - 1)) := by
  have hr' : (2 : ℚ) ≤ r := by exact_mod_cast hr2
  split_ifs <;> first | positivity | exact div_nonneg (by linarith) (by linarith)

end UnifiedPow3Graham

/-- Hypothesis 1: `a % 4 = 2` Cunningham-chain bound for `c = 3 ^ e` with `5 <= e`, `e % 4 != 2`
(eliminating `e = 3`, `e = 4`, and all `e % 4 = 2`), `20 <= a`, 5-adic LTE `not (5 | a)`,
`5 in S`, `forall p in S, p % 5 != 4`, forced zero-child `7 in S` when `e % 6 = 3`, and
forced `7 in S` for `e <= 8`. -/
def H1 : Prop :=
  ∀ e : ℕ, 5 ≤ e → e % 4 ≠ 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * 3 ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      20 ≤ a → a % 4 = 2 → ¬ 5 ∣ a → 5 ∈ S → (∀ p ∈ S, p % 5 ≠ 4) →
      (e % 6 = 3 → 7 ∈ S ∧ ∀ p ∈ S, ¬ 7 ∣ p + 1) →
      (e ≤ 8 → 7 ∈ S) →
      ¬ 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ M2

/-- Hypothesis 2: `4 | a` Cunningham-chain bound for `c = 3 ^ e` with `6 <= e`, `e % 4 = 2`
(`5 | 1 + 3 ^ e`), `20 <= a`, forced `5 in S`, `forall p in S, p % 5 != 4`, forced seed prime
`p0 in S` with `p0 | 2 ^ a + 1` and `p0 % 24 = 17`, and forced `7 in S` for `e <= 8`. -/
def H2 : Prop :=
  ∀ e : ℕ, 6 ≤ e → e % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * 3 ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      20 ≤ a → 4 ∣ a → 5 ∈ S → (∀ p ∈ S, p % 5 ≠ 4) →
      (∃ p₀ ∈ S, p₀ ∣ 2 ^ a + 1 ∧ p₀ % 24 = 17) →
      (e ≤ 8 → 7 ∈ S) →
      ¬ 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ M2

/-- Hypothesis 3: `4 | a` Cunningham-chain bound for `c = 3 ^ e` with `5 <= e`, `e % 4 != 2`
(eliminating `e = 3` and separating `e = 4`), `20 <= a`, forced seed prime `p0 in S` with
`p0 | 2 ^ a + 1` and `p0 % 24 = 17`, forced zero-child `7 in S` when `e % 6 = 3`, and
forced `7 in S` when `e = 5`. -/
def H3 : Prop :=
  ∀ e : ℕ, 5 ≤ e → e % 4 ≠ 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * 3 ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      20 ≤ a → 4 ∣ a →
      (∃ p₀ ∈ S, p₀ ∣ 2 ^ a + 1 ∧ p₀ % 24 = 17) →
      (e % 6 = 3 → 7 ∈ S ∧ ∀ p ∈ S, ¬ 7 ∣ p + 1) →
      (e = 5 → 7 ∈ S) →
      ¬ 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ M2

/-- Hypothesis 4: `4 | a` Cunningham-chain bound for the single isolated core `c = 3 ^ 4 = 81`,
with `20 <= a`, forced `{5, 7, 11, 13, 41} subset S`, and forced seed prime `p0 in S` with
`p0 | 2 ^ a + 1`, `p0 % 24 = 17`, `113 <= p0`, and `L_c(3) = {5, 11, 41, p0}`. -/
def H4 : Prop :=
  ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2 ^ a * 3 ^ 4
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    20 ≤ a → 4 ∣ a →
    ({5, 7, 11, 13, 41} : Finset ℕ) ⊆ S →
    (∃ p₀ ∈ S, p₀ ∣ 2 ^ a + 1 ∧ p₀ % 24 = 17 ∧ 113 ≤ p₀ ∧
      ∀ r ∈ S, 3 ∣ r + 1 → r ∈ ({5, 11, 41, p₀} : Finset ℕ)) →
    ¬ 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
    (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ M2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H1_R1.H1 := by
  intro h1 h2 h3 h4 e he3 hnosq
  have hseed4 : ∀ (a : ℕ) (S : Finset ℕ), 20 ≤ a → 4 ∣ a →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      (2 ^ a + 1) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * 3 ^ e * ∏ p ∈ S, p →
      ∃ p₀ ∈ S, p₀ ∣ 2 ^ a + 1 ∧ p₀ % 24 = 17 := fun a S ha20 h4a hS' hbal' => by
    have ha_even : Even a := by obtain ⟨k, rfl⟩ := h4a; exact ⟨2 * k, by ring⟩
    obtain ⟨p₀, hp₀pf, hp₀3⟩ := exists_prime_mod3_eq2_of_mod3_eq2 (two_pow_even_mod_three ha_even)
    have hp₀p : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀pf
    have hp₀d : p₀ ∣ 2 ^ a + 1 := Nat.dvd_of_mem_primeFactors hp₀pf
    have hp₀2 : p₀ ≠ 2 := fun h2 => by
      have : 2 ∣ 2 ^ a + 1 := h2 ▸ hp₀d
      have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      omega
    have hp₀3' : p₀ ≠ 3 := by omega
    have hp₀8 : p₀ % 8 = 1 := mod_eight_of_dvd_two_pow_four_dvd hp₀p hp₀2 (by omega) h4a hp₀d
    have hp₀S : p₀ ∈ S := mem_S_of_dvd_lhs3 hS' hbal' hp₀p hp₀2 hp₀3'
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp₀d _) _)
    exact ⟨p₀, hp₀S, hp₀d, by omega⟩
  have h7_of_5zc : ∀ (a : ℕ) (S : Finset ℕ), 20 ≤ a → 5 ≤ e → e ≤ 8 →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      (2 ^ a + 1) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * 3 ^ e * ∏ p ∈ S, p →
      5 ∈ S → (5 ∣ 2 ^ a + 1 ∨ 5 ∣ 1 + 3 ^ e) → (∀ p ∈ S, p % 5 ≠ 4) → 7 ∈ S := by
    intro a S ha20 he5 he8 hS' hbal' h5S h5zc hno5
    by_contra h7n
    have hg := graham_pow3 ha20 hS' hbal'
    rw [if_pos h7n] at hg
    set Lc := S.filter (fun r => 3 ∣ r + 1)
    have h5Lc : 5 ∈ Lc := Finset.mem_filter.mpr ⟨h5S, by norm_num⟩
    have hsum := sum_fac3_le_e (Finset.filter_subset (fun r => 3 ∣ r + 1) S) hS' hbal'
    have hsum_er : ∑ r ∈ Lc.erase 5, (r + 1).factorization 3 ≤ e - 1 := by
      rw [← Finset.add_sum_erase Lc _ h5Lc] at hsum
      have h1 : 1 ≤ (5 + 1).factorization 3 :=
        ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
      omega
    have hcard_er : (Lc.erase 5).card ≤ e - 1 :=
      card_le_of_sum_fac3 (fun r hr => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2) hsum_er
    let F : ℕ → ℚ := fun r =>
      if r ∣ 2 ^ a + 1 ∨ r ∣ 1 + 3 ^ e then 1 + 1 / (r : ℚ)
      else if r = 23 then 64 / 61
      else 2 * ((r : ℚ) + 1) / (2 * (r : ℚ) - 1)
    let G : ℕ → ℚ := fun r => 2 * ((r : ℚ) + 1) / (2 * (r : ℚ) - 1)
    have hF5 : F 5 = 6 / 5 := by dsimp [F]; rw [if_pos h5zc]; norm_num
    have hsplit_er : ∏ r ∈ Lc, F r = (6 / 5) * ∏ r ∈ Lc.erase 5, F r := by
      rw [← Finset.mul_prod_erase Lc F h5Lc, hF5]
    have htail_le : ∏ r ∈ Lc.erase 5, F r ≤
        (∏ r ∈ ({11, 17, 23} : Finset ℕ), G r) * ((28 / 27 : ℚ) ^ ((e - 1) - 3)) := by
      refine prod_split_small_tail (A := {11, 17, 23}) (B := e - 1) hcard_er (by simp; omega)
        (fun r hr => leaf_factor_nonneg (hS' r (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).1).1.two_le)
        (fun r hr => leaf_factor_le (hS' r (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).1).1.two_le)
        (fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> (dsimp [G]; norm_num))
        (by norm_num)
        (fun r hr hrn => by
          have hrS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).1
          have hr3 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
          have hrne5 : r ≠ 5 := (Finset.mem_erase.mp hr).1
          have hr5 : r % 5 ≠ 4 := hno5 r hrS
          have hcas := prime_mod3_cases (hS' r hrS).1 (hS' r hrS).2.1 hr3
          have hge41 : 41 ≤ r := by
            have hrne11 : r ≠ 11 := fun h => hrn (by subst h; decide)
            have hrne17 : r ≠ 17 := fun h => hrn (by subst h; decide)
            have hrne23 : r ≠ 23 := fun h => hrn (by subst h; decide)
            omega
          exact (one_step_anti (by norm_num) hge41).trans (by norm_num))
    have hA_val : ∏ r ∈ ({11, 17, 23} : Finset ℕ), G r = (8 / 7) * (12 / 11) * (16 / 15) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      dsimp [G]; norm_num
    rw [hA_val] at htail_le
    have h3e : (1 + 1 / (3 : ℚ) ^ e) ≤ 1 + 1 / (3 : ℚ) ^ 5 := by
      have : (3 : ℚ) ^ 5 ≤ (3 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he5
      linarith [one_div_le_one_div_of_le (by positivity) this]
    have hpow_le : ((28 / 27 : ℚ) ^ ((e - 1) - 3)) ≤ (28 / 27 : ℚ) ^ 4 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod_le : ∏ r ∈ Lc, F r ≤ (6 / 5) * ((8 / 7) * (12 / 11) * (16 / 15) * (28 / 27) ^ 4) := by
      rw [hsplit_er]
      exact mul_le_mul_of_nonneg_left (htail_le.trans (mul_le_mul_of_nonneg_left hpow_le (by norm_num))) (by norm_num)
    have hprod_nonneg : (0 : ℚ) ≤ ∏ r ∈ Lc, F r :=
      Finset.prod_nonneg fun r hr => leaf_factor_nonneg (hS' r (Finset.mem_filter.mp hr).1).1.two_le
    have h2 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (3 : ℚ) ^ 5) *
        (1 * (256 / 243) * (127 / 126) * (2048 / 2047)) *
        ((6 / 5) * ((8 / 7) * (12 / 11) * (16 / 15) * (28 / 27) ^ 4)) := by
      refine hg.trans (mul_le_mul ?_ hprod_le hprod_nonneg (by positivity))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3e (by positivity)) (by positivity)
    norm_num at h2
  have hkill_e3 : e = 3 → ∀ (a : ℕ) (S : Finset ℕ), 20 ≤ a → Even a →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      (2 ^ a + 1) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * 3 ^ e * ∏ p ∈ S, p → False := by
    intro heq3 a S ha20 ha_even hS' hbal'
    subst heq3
    have h7c : 7 ∣ 1 + 3 ^ 3 := by norm_num
    have h7S : 7 ∈ S := mem_S_of_dvd_lhs3 hS' hbal' (by norm_num) (by norm_num) (by norm_num)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h7c _) _)
    have hg := graham_pow3 ha20 hS' hbal'
    rw [if_neg (not_not.mpr h7S), if_pos h7c] at hg
    set Lc := S.filter (fun r => 3 ∣ r + 1)
    let F : ℕ → ℚ := fun r =>
      if r ∣ 2 ^ a + 1 ∨ r ∣ 1 + 3 ^ 3 then 1 + 1 / (r : ℚ)
      else if r = 23 then 64 / 61
      else 2 * ((r : ℚ) + 1) / (2 * (r : ℚ) - 1)
    have hsum := sum_fac3_le_e (Finset.filter_subset (fun r => 3 ∣ r + 1) S) hS' hbal'
    have hFpos : ∀ r ∈ Lc, 0 ≤ F r := fun r hr =>
      leaf_factor_nonneg (hS' r (Finset.mem_filter.mp hr).1).1.two_le
    have hmod4 : a % 4 = 0 ∨ a % 4 = 2 := by obtain ⟨m, rfl⟩ := ha_even; omega
    rcases hmod4 with h40 | h42
    · obtain ⟨p₀, hp₀S, hp₀d, hp₀24⟩ := hseed4 a S ha20 (Nat.dvd_of_mod_eq_zero h40) hS' hbal'
      have hp₀Lc : p₀ ∈ Lc := Finset.mem_filter.mpr ⟨hp₀S, by omega⟩
      have hFp₀ : F p₀ = 1 + 1 / (p₀ : ℚ) := by
        have hc : p₀ ∣ 2 ^ a + 1 ∨ p₀ ∣ 1 + 3 ^ 3 := Or.inl hp₀d
        change (if p₀ ∣ 2 ^ a + 1 ∨ p₀ ∣ 1 + 3 ^ 3 then 1 + 1 / (p₀ : ℚ) else _) = _
        rw [if_pos hc]
      have hsplit : ∏ r ∈ Lc, F r = (1 + 1 / (p₀ : ℚ)) * ∏ r ∈ Lc.erase p₀, F r := by
        rw [← Finset.mul_prod_erase Lc F hp₀Lc, hFp₀]
      by_cases hp17 : p₀ = 17
      · have hsum_er : ∑ r ∈ Lc.erase p₀, (r + 1).factorization 3 ≤ 1 := by
          rw [← Finset.add_sum_erase Lc _ hp₀Lc] at hsum
          have h2 : 2 ≤ (p₀ + 1).factorization 3 := by
            rw [hp17]; exact ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
          omega
        have hcard_er : (Lc.erase p₀).card ≤ 1 :=
          card_le_of_sum_fac3 (fun r hr => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2) hsum_er
        have her_le : ∏ r ∈ Lc.erase p₀, F r ≤ 4 / 3 :=
          prod_le_one_bound hcard_er (by norm_num) fun r hr => by
            have hrS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).1
            have hr3 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
            have hcas := prime_mod3_cases (hS' r hrS).1 (hS' r hrS).2.1 hr3
            exact (leaf_factor_le (hS' r hrS).1.two_le).trans ((one_step_anti (by norm_num) (by omega : 5 ≤ r)).trans (by norm_num))
        have hprod_le : ∏ r ∈ Lc, F r ≤ (18 / 17) * (4 / 3) := by
          rw [hsplit]
          exact mul_le_mul (by rw [hp17]; norm_num) her_le
            (Finset.prod_nonneg fun r hr => hFpos r (Finset.mem_of_mem_erase hr)) (by norm_num)
        have h2 := hg.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))
        norm_num at h2
      · have hp41 : 41 ≤ p₀ := by omega
        have hsum_er : ∑ r ∈ Lc.erase p₀, (r + 1).factorization 3 ≤ 2 := by
          rw [← Finset.add_sum_erase Lc _ hp₀Lc] at hsum
          have h1 : 1 ≤ (p₀ + 1).factorization 3 :=
            ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (Nat.succ_ne_zero p₀)).mp
              (by simpa only [pow_one] using (Finset.mem_filter.mp hp₀Lc).2)
          omega
        have hcard_er : (Lc.erase p₀).card ≤ 2 :=
          card_le_of_sum_fac3 (fun r hr => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2) hsum_er
        have her_le : ∏ r ∈ Lc.erase p₀, F r ≤ (4 / 3) * (8 / 7) :=
          prod_le_two_bounds (M1 := 5) hcard_er (by norm_num) (by norm_num) (by norm_num)
            (fun r hr => hFpos r (Finset.mem_of_mem_erase hr))
            (fun r hr => by
              have hrS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).1
              have hcas := prime_mod3_cases (hS' r hrS).1 (hS' r hrS).2.1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
              exact (leaf_factor_le (hS' r hrS).1.two_le).trans ((one_step_anti (by norm_num) (by omega : 5 ≤ r)).trans (by norm_num)))
            (fun r hr hrne5 => by
              have hrS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).1
              have hcas := prime_mod3_cases (hS' r hrS).1 (hS' r hrS).2.1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
              exact (leaf_factor_le (hS' r hrS).1.two_le).trans ((one_step_anti (by norm_num) (by omega : 11 ≤ r)).trans (by norm_num)))
        have hp₀_le : 1 + 1 / (p₀ : ℚ) ≤ 42 / 41 := by
          have hp' : (41 : ℚ) ≤ p₀ := by exact_mod_cast hp41
          linarith [one_div_le_one_div_of_le (by norm_num) hp']
        have hprod_le : ∏ r ∈ Lc, F r ≤ (42 / 41) * ((4 / 3) * (8 / 7)) := by
          rw [hsplit]
          exact mul_le_mul hp₀_le her_le
            (Finset.prod_nonneg fun r hr => hFpos r (Finset.mem_of_mem_erase hr)) (by norm_num)
        have h2 := hg.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))
        norm_num at h2
    · have h5seed : 5 ∣ 2 ^ a + 1 := by
        simpa using five_pow_dvd_two_pow_add_one (k := 0) h42 (one_dvd a)
      have h5S : 5 ∈ S := mem_S_of_dvd_lhs3 hS' hbal' (by norm_num) (by norm_num) (by norm_num)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5seed _) _)
      have h5Lc : 5 ∈ Lc := Finset.mem_filter.mpr ⟨h5S, by norm_num⟩
      have hF5 : F 5 = 6 / 5 := by
        have hc : 5 ∣ 2 ^ a + 1 ∨ 5 ∣ 1 + 3 ^ 3 := Or.inl h5seed
        change (if 5 ∣ 2 ^ a + 1 ∨ 5 ∣ 1 + 3 ^ 3 then 1 + 1 / ((5 : ℕ) : ℚ) else _) = 6 / 5
        rw [if_pos hc]; norm_num
      have hsplit : ∏ r ∈ Lc, F r = (6 / 5) * ∏ r ∈ Lc.erase 5, F r := by
        rw [← Finset.mul_prod_erase Lc F h5Lc, hF5]
      have hsum_er : ∑ r ∈ Lc.erase 5, (r + 1).factorization 3 ≤ 2 := by
        rw [← Finset.add_sum_erase Lc _ h5Lc] at hsum
        have h1 : 1 ≤ (5 + 1).factorization 3 :=
          ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
        omega
      have hcard_er : (Lc.erase 5).card ≤ 2 :=
        card_le_of_sum_fac3 (fun r hr => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2) hsum_er
      have her_le : ∏ r ∈ Lc.erase 5, F r ≤ (8 / 7) * (12 / 11) :=
        prod_le_two_bounds (M1 := 11) hcard_er (by norm_num) (by norm_num) (by norm_num)
          (fun r hr => hFpos r (Finset.mem_of_mem_erase hr))
          (fun r hr => by
            have hrS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).1
            have hrne5 : r ≠ 5 := (Finset.mem_erase.mp hr).1
            have hcas := prime_mod3_cases (hS' r hrS).1 (hS' r hrS).2.1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
            exact (leaf_factor_le (hS' r hrS).1.two_le).trans ((one_step_anti (by norm_num) (by omega : 11 ≤ r)).trans (by norm_num)))
          (fun r hr hrne11 => by
            have hrS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).1
            have hrne5 : r ≠ 5 := (Finset.mem_erase.mp hr).1
            have hcas := prime_mod3_cases (hS' r hrS).1 (hS' r hrS).2.1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
            exact (leaf_factor_le (hS' r hrS).1.two_le).trans ((one_step_anti (by norm_num) (by omega : 17 ≤ r)).trans (by norm_num)))
      have hprod_le : ∏ r ∈ Lc, F r ≤ (6 / 5) * ((8 / 7) * (12 / 11)) := by
        rw [hsplit]; exact mul_le_mul_of_nonneg_left her_le (by norm_num)
      have h2 := hg.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))
      norm_num at h2
  have hkill_e4_2m4 : e = 4 → ∀ (a : ℕ) (S : Finset ℕ), 20 ≤ a → a % 4 = 2 →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      (2 ^ a + 1) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * 3 ^ e * ∏ p ∈ S, p → False := by
    intro heq4 a S ha20 h42 hS' hbal'
    subst heq4
    have h41c : 41 ∣ 1 + 3 ^ 4 := by norm_num
    have h41S : 41 ∈ S := mem_S_of_dvd_lhs3 hS' hbal' (by norm_num) (by norm_num) (by norm_num)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h41c _) _)
    have h5seed : 5 ∣ 2 ^ a + 1 := by
      simpa using five_pow_dvd_two_pow_add_one (k := 0) h42 (one_dvd a)
    have h5S : 5 ∈ S := mem_S_of_dvd_lhs3 hS' hbal' (by norm_num) (by norm_num) (by norm_num)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5seed _) _)
    have hno5 : ∀ p ∈ S, p % 5 ≠ 4 := fun p hp hm =>
      seed_disjoint_child3 hS' hbal' (by norm_num) (by norm_num) (by norm_num) h5seed hp (by omega)
    have hg := graham_pow3 ha20 hS' hbal'
    have hB7_le : (if 7 ∉ S then (1 : ℚ) else if 7 ∣ 1 + 3 ^ 4 then 8 / 7 else if 13 ∉ S then 52 / 45 else 64 / 51) ≤ 64 / 51 := by
      split_ifs <;> norm_num
    set Lc := S.filter (fun r => 3 ∣ r + 1)
    let F : ℕ → ℚ := fun r =>
      if r ∣ 2 ^ a + 1 ∨ r ∣ 1 + 3 ^ 4 then 1 + 1 / (r : ℚ)
      else if r = 23 then 64 / 61
      else 2 * ((r : ℚ) + 1) / (2 * (r : ℚ) - 1)
    have hFpos : ∀ r ∈ Lc, 0 ≤ F r := fun r hr =>
      leaf_factor_nonneg (hS' r (Finset.mem_filter.mp hr).1).1.two_le
    have h5Lc : 5 ∈ Lc := Finset.mem_filter.mpr ⟨h5S, by norm_num⟩
    have h41Lc : 41 ∈ Lc.erase 5 := Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_filter.mpr ⟨h41S, by norm_num⟩⟩
    have hF5 : F 5 = 6 / 5 := by
      have hc : 5 ∣ 2 ^ a + 1 ∨ 5 ∣ 1 + 3 ^ 4 := Or.inl h5seed
      change (if 5 ∣ 2 ^ a + 1 ∨ 5 ∣ 1 + 3 ^ 4 then 1 + 1 / ((5 : ℕ) : ℚ) else _) = 6 / 5
      rw [if_pos hc]; norm_num
    have hF41 : F 41 = 42 / 41 := by
      have hc : 41 ∣ 2 ^ a + 1 ∨ 41 ∣ 1 + 3 ^ 4 := Or.inr h41c
      change (if 41 ∣ 2 ^ a + 1 ∨ 41 ∣ 1 + 3 ^ 4 then 1 + 1 / ((41 : ℕ) : ℚ) else _) = 42 / 41
      rw [if_pos hc]; norm_num
    set T := (Lc.erase 5).erase 41
    have hsplit : ∏ r ∈ Lc, F r = (6 / 5) * ((42 / 41) * ∏ r ∈ T, F r) := by
      rw [← Finset.mul_prod_erase Lc F h5Lc, hF5, ← Finset.mul_prod_erase (Lc.erase 5) F h41Lc, hF41]
    have hsum := sum_fac3_le_e (Finset.filter_subset (fun r => 3 ∣ r + 1) S) hS' hbal'
    have hsum_T : ∑ r ∈ T, (r + 1).factorization 3 ≤ 2 := by
      rw [← Finset.add_sum_erase Lc _ h5Lc, ← Finset.add_sum_erase (Lc.erase 5) _ h41Lc] at hsum
      have h1 : 1 ≤ (5 + 1).factorization 3 :=
        ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
      have h2 : 1 ≤ (41 + 1).factorization 3 :=
        ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
      dsimp only [T]; omega
    have hT_le : ∏ r ∈ T, F r ≤ (8 / 7) * (64 / 61) := by
      by_cases h17 : 17 ∈ T
      · rw [prod_eq_17_of_sum2 h17 (fun r hr => (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).2) hsum_T]
        exact (leaf_factor_le (by norm_num : 2 ≤ 17)).trans (by norm_num)
      · have hcardT : T.card ≤ 2 :=
          card_le_of_sum_fac3
            (fun r hr => (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).2) hsum_T
        refine prod_le_two_bounds (M1 := 11) hcardT (by norm_num) (by norm_num) (by norm_num)
          (fun r hr => hFpos r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)))
          (fun r hr => by
            have hrS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).1
            have hrne5 : r ≠ 5 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1
            have hcas := prime_mod3_cases (hS' r hrS).1 (hS' r hrS).2.1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).2
            exact (leaf_factor_le (hS' r hrS).1.two_le).trans ((one_step_anti (by norm_num) (by omega : 11 ≤ r)).trans (by norm_num)))
          (fun r hr hrne11 => by
            have hrS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).1
            have hrne5 : r ≠ 5 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1
            have hrne17 : r ≠ 17 := fun h => h17 (h ▸ hr)
            have hrne41 : r ≠ 41 := (Finset.mem_erase.mp hr).1
            have hr5 : r % 5 ≠ 4 := hno5 r hrS
            have hcas := prime_mod3_cases (hS' r hrS).1 (hS' r hrS).2.1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).2
            by_cases e23 : r = 23
            · subst e23; dsimp [F]; split_ifs <;> norm_num
            · exact (leaf_factor_le (hS' r hrS).1.two_le).trans ((one_step_anti (by norm_num) (by omega : 47 ≤ r)).trans (by norm_num)))
    have hprod_le : ∏ r ∈ Lc, F r ≤ (6 / 5) * ((42 / 41) * ((8 / 7) * (64 / 61))) := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT_le (by norm_num)) (by norm_num)
    have hM_le : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (3 : ℚ) ^ 4) *
        ((if 7 ∉ S then (1 : ℚ) else if 7 ∣ 1 + 3 ^ 4 then 8 / 7 else if 13 ∉ S then 52 / 45 else 64 / 51) *
          (256 / 243) * (127 / 126) * (2048 / 2047)) ≤
        (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (3 : ℚ) ^ 4) *
          ((64 / 51) * (256 / 243) * (127 / 126) * (2048 / 2047)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB7_le (by norm_num)) (by norm_num)) (by norm_num))
        (by positivity)
    have h2 := hg.trans (mul_le_mul hM_le hprod_le (Finset.prod_nonneg hFpos) (by positivity))
    norm_num at h2
  by_cases heq3 : e = 3
  · refine ⟨(2 ^ 20 + 1) * (1 + 3 ^ e), fun a S => ?_⟩
    dsimp only
    intro ha5 ha_even _ _ hSsub hSprime hbal
    by_cases ha20 : 20 ≤ a
    · obtain ⟨hS', hbal'⟩ := setup_pow3 he3 (by omega) hSprime hbal
      exact (hkill_e3 heq3 a S ha20 ha_even hS' hbal').elim
    · exact card_le_of_lt20 (by omega) (by omega) ha20 hSsub
  by_cases heq4 : e = 4
  · subst heq4
    obtain ⟨M4, hM4⟩ := h4
    refine ⟨max ((2 ^ 20 + 1) * (1 + 3 ^ 4)) M4, fun a S => ?_⟩
    dsimp only
    intro ha5 ha_even hnot3 hS4 hSsub hSprime hbal
    by_cases ha20 : 20 ≤ a
    · obtain ⟨hS', hbal'⟩ := setup_pow3 he3 (by omega) hSprime hbal
      have hmod4 : a % 4 = 0 ∨ a % 4 = 2 := by obtain ⟨m, rfl⟩ := ha_even; omega
      rcases hmod4 with h40 | h42
      · have h4a : 4 ∣ a := Nat.dvd_of_mod_eq_zero h40
        have h41c : 41 ∣ 1 + 3 ^ 4 := by norm_num
        have h41S : 41 ∈ S := mem_S_of_dvd_lhs3 hS' hbal' (by norm_num) (by norm_num) (by norm_num)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h41c _) _)
        obtain ⟨p₀, hp₀S, hp₀d, hp₀24⟩ := hseed4 a S ha20 h4a hS' hbal'
        have hp₀ne41 : p₀ ≠ 41 := fun heq => by
          apply no_sq_dvd_lhs3 (r := 41) hS' hbal' (by norm_num) (by norm_num) (by norm_num)
          rw [pow_two]
          exact dvd_mul_of_dvd_left (mul_dvd_mul (heq ▸ hp₀d) h41c) _
        set Lc := S.filter (fun r => 3 ∣ r + 1)
        let F : ℕ → ℚ := fun r =>
          if r ∣ 2 ^ a + 1 ∨ r ∣ 1 + 3 ^ 4 then 1 + 1 / (r : ℚ)
          else if r = 23 then 64 / 61
          else 2 * ((r : ℚ) + 1) / (2 * (r : ℚ) - 1)
        have hFpos : ∀ r ∈ Lc, 0 ≤ F r := fun r hr =>
          leaf_factor_nonneg (hS' r (Finset.mem_filter.mp hr).1).1.two_le
        have h41Lc : 41 ∈ Lc := Finset.mem_filter.mpr ⟨h41S, by norm_num⟩
        have hp₀Lc : p₀ ∈ Lc.erase 41 := Finset.mem_erase.mpr ⟨hp₀ne41, Finset.mem_filter.mpr ⟨hp₀S, by omega⟩⟩
        have hF41 : F 41 = 42 / 41 := by
          have hc : 41 ∣ 2 ^ a + 1 ∨ 41 ∣ 1 + 3 ^ 4 := Or.inr h41c
          change (if 41 ∣ 2 ^ a + 1 ∨ 41 ∣ 1 + 3 ^ 4 then 1 + 1 / ((41 : ℕ) : ℚ) else _) = 42 / 41
          rw [if_pos hc]; norm_num
        have hFp₀ : F p₀ = 1 + 1 / (p₀ : ℚ) := by
          have hc : p₀ ∣ 2 ^ a + 1 ∨ p₀ ∣ 1 + 3 ^ 4 := Or.inl hp₀d
          change (if p₀ ∣ 2 ^ a + 1 ∨ p₀ ∣ 1 + 3 ^ 4 then 1 + 1 / (p₀ : ℚ) else _) = _
          rw [if_pos hc]
        set T := (Lc.erase 41).erase p₀
        have hsplit : ∏ r ∈ Lc, F r = (42 / 41) * ((1 + 1 / (p₀ : ℚ)) * ∏ r ∈ T, F r) := by
          rw [← Finset.mul_prod_erase Lc F h41Lc, hF41, ← Finset.mul_prod_erase (Lc.erase 41) F hp₀Lc, hFp₀]
        have hsum := sum_fac3_le_e (Finset.filter_subset (fun r => 3 ∣ r + 1) S) hS' hbal'
        have hg := graham_pow3 ha20 hS' hbal'
        have hB7_le : (if 7 ∉ S then (1 : ℚ) else if 7 ∣ 1 + 3 ^ 4 then 8 / 7 else if 13 ∉ S then 52 / 45 else 64 / 51) ≤ 64 / 51 := by
          split_ifs <;> norm_num
        have hM_le : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (3 : ℚ) ^ 4) *
            ((if 7 ∉ S then (1 : ℚ) else if 7 ∣ 1 + 3 ^ 4 then 8 / 7 else if 13 ∉ S then 52 / 45 else 64 / 51) *
              (256 / 243) * (127 / 126) * (2048 / 2047)) ≤
            (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (3 : ℚ) ^ 4) *
              ((64 / 51) * (256 / 243) * (127 / 126) * (2048 / 2047)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB7_le (by norm_num)) (by norm_num)) (by norm_num))
            (by positivity)
        have hp₀ne17 : p₀ ≠ 17 := by
          intro hp17
          have hsum_T : ∑ r ∈ T, (r + 1).factorization 3 ≤ 1 := by
            rw [← Finset.add_sum_erase Lc _ h41Lc, ← Finset.add_sum_erase (Lc.erase 41) _ hp₀Lc] at hsum
            have h1 : 1 ≤ (41 + 1).factorization 3 :=
              ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
            have h2 : 2 ≤ (p₀ + 1).factorization 3 := by
              rw [hp17]; exact ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
            dsimp only [T]; omega
          have hcardT : T.card ≤ 1 :=
            card_le_of_sum_fac3
              (fun r hr => (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).2) hsum_T
          have hT_le : ∏ r ∈ T, F r ≤ 4 / 3 :=
            prod_le_one_bound hcardT (by norm_num) fun r hr => by
              have hrS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).1
              have hcas := prime_mod3_cases (hS' r hrS).1 (hS' r hrS).2.1
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).2
              exact (leaf_factor_le (hS' r hrS).1.two_le).trans ((one_step_anti (by norm_num) (by omega : 5 ≤ r)).trans (by norm_num))
          have hprod_le : ∏ r ∈ Lc, F r ≤ (42 / 41) * ((18 / 17) * (4 / 3)) := by
            rw [hsplit, hp17]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (by norm_num) hT_le
              (Finset.prod_nonneg fun r hr => hFpos r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))) (by norm_num)) (by norm_num)
          have h2 := hg.trans (mul_le_mul hM_le hprod_le (Finset.prod_nonneg hFpos) (by positivity))
          norm_num at h2
        have hp₀89 : 89 ≤ p₀ := by
          have hp₀p := (hS' p₀ hp₀S).1
          by_contra hlt; interval_cases p₀ <;>
            first | exact hp₀ne17 rfl | exact hp₀ne41 rfl | omega | norm_num at hp₀p
        have hp₀_le89 : 1 + 1 / (p₀ : ℚ) ≤ 90 / 89 := by
          have hp' : (89 : ℚ) ≤ p₀ := by exact_mod_cast hp₀89
          linarith [one_div_le_one_div_of_le (by norm_num) hp']
        have hsum_T : ∑ r ∈ T, (r + 1).factorization 3 ≤ 2 := by
          rw [← Finset.add_sum_erase Lc _ h41Lc, ← Finset.add_sum_erase (Lc.erase 41) _ hp₀Lc] at hsum
          have h1 : 1 ≤ (41 + 1).factorization 3 :=
            ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
          have h2 : 1 ≤ (p₀ + 1).factorization 3 :=
            ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (Nat.succ_ne_zero p₀)).mp
              (by simpa only [pow_one] using (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp₀Lc)).2)
          dsimp only [T]; omega
        have hcardT : T.card ≤ 2 :=
          card_le_of_sum_fac3
            (fun r hr => (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).2) hsum_T
        have h5S : 5 ∈ S := by
          by_contra h5n
          have hT_le : ∏ r ∈ T, F r ≤ (8 / 7) * (12 / 11) :=
            prod_le_two_bounds (M1 := 11) hcardT (by norm_num) (by norm_num) (by norm_num)
              (fun r hr => hFpos r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)))
              (fun r hr => by
                have hrS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).1
                have hrne5 : r ≠ 5 := fun h => h5n (h ▸ hrS)
                have hcas := prime_mod3_cases (hS' r hrS).1 (hS' r hrS).2.1
                  (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).2
                exact (leaf_factor_le (hS' r hrS).1.two_le).trans ((one_step_anti (by norm_num) (by omega : 11 ≤ r)).trans (by norm_num)))
              (fun r hr hrne11 => by
                have hrS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).1
                have hrne5 : r ≠ 5 := fun h => h5n (h ▸ hrS)
                have hcas := prime_mod3_cases (hS' r hrS).1 (hS' r hrS).2.1
                  (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).2
                exact (leaf_factor_le (hS' r hrS).1.two_le).trans ((one_step_anti (by norm_num) (by omega : 17 ≤ r)).trans (by norm_num)))
          have hprod_le : ∏ r ∈ Lc, F r ≤ (42 / 41) * ((90 / 89) * ((8 / 7) * (12 / 11))) := by
            rw [hsplit]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hp₀_le89 hT_le
              (Finset.prod_nonneg fun r hr => hFpos r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))) (by norm_num)) (by norm_num)
          have h2 := hg.trans (mul_le_mul hM_le hprod_le (Finset.prod_nonneg hFpos) (by positivity))
          norm_num at h2
        have h11S : 11 ∈ S := by
          by_contra h11n
          have hT_le : ∏ r ∈ T, F r ≤ (4 / 3) * (16 / 15) := by
            by_cases h17 : 17 ∈ T
            · rw [prod_eq_17_of_sum2 h17 (fun r hr => (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).2) hsum_T]
              exact (leaf_factor_le (by norm_num : 2 ≤ 17)).trans (by norm_num)
            · refine prod_le_two_bounds (M1 := 5) hcardT (by norm_num) (by norm_num) (by norm_num)
                (fun r hr => hFpos r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)))
                (fun r hr => by
                  have hrS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).1
                  have hcas := prime_mod3_cases (hS' r hrS).1 (hS' r hrS).2.1
                    (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).2
                  exact (leaf_factor_le (hS' r hrS).1.two_le).trans ((one_step_anti (by norm_num) (by omega : 5 ≤ r)).trans (by norm_num)))
                (fun r hr hrne5 => by
                  have hrS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).1
                  have hrne11 : r ≠ 11 := fun h => h11n (h ▸ hrS)
                  have hrne17 : r ≠ 17 := fun h => h17 (h ▸ hr)
                  have hcas := prime_mod3_cases (hS' r hrS).1 (hS' r hrS).2.1
                    (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).2
                  exact (leaf_factor_le (hS' r hrS).1.two_le).trans ((one_step_anti (by norm_num) (by omega : 23 ≤ r)).trans (by norm_num)))
          have hprod_le : ∏ r ∈ Lc, F r ≤ (42 / 41) * ((90 / 89) * ((4 / 3) * (16 / 15))) := by
            rw [hsplit]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hp₀_le89 hT_le
              (Finset.prod_nonneg fun r hr => hFpos r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))) (by norm_num)) (by norm_num)
          have h2 := hg.trans (mul_le_mul hM_le hprod_le (Finset.prod_nonneg hFpos) (by positivity))
          norm_num at h2
        have h5T : 5 ∈ T := Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_filter.mpr ⟨h5S, by norm_num⟩⟩⟩
        have h11T : 11 ∈ T.erase 5 := Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_filter.mpr ⟨h11S, by norm_num⟩⟩⟩⟩
        have hp₀113 : 113 ≤ p₀ := by
          have hp₀ne89 : p₀ ≠ 89 := by
            intro hp89
            rw [← Finset.add_sum_erase Lc _ h41Lc, ← Finset.add_sum_erase (Lc.erase 41) _ hp₀Lc,
              ← Finset.add_sum_erase T _ h5T, ← Finset.add_sum_erase (T.erase 5) _ h11T] at hsum
            have h1 : 1 ≤ (41 + 1).factorization 3 := ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
            have h2 : 2 ≤ (p₀ + 1).factorization 3 := by
              rw [hp89]; exact ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
            have h3' : 1 ≤ (5 + 1).factorization 3 := ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
            have h4' : 1 ≤ (11 + 1).factorization 3 := ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
            omega
          omega
        have hT_eq : T = {5, 11} := by
          have hsum_er : ∑ r ∈ (T.erase 5).erase 11, (r + 1).factorization 3 = 0 := by
            rw [← Finset.add_sum_erase T _ h5T, ← Finset.add_sum_erase (T.erase 5) _ h11T] at hsum_T
            have h1 : 1 ≤ (5 + 1).factorization 3 := ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
            have h2 : 1 ≤ (11 + 1).factorization 3 := ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
            omega
          have hcard0 : ((T.erase 5).erase 11).card = 0 :=
            Nat.eq_zero_of_le_zero (card_le_of_sum_fac3
              (fun r hr => (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))))).2)
              (le_of_eq hsum_er))
          have hemp := Finset.card_eq_zero.mp hcard0
          ext r; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hr
            by_cases e5 : r = 5
            · exact Or.inl e5
            · by_cases e11 : r = 11
              · exact Or.inr e11
              · have : r ∈ (T.erase 5).erase 11 := Finset.mem_erase.mpr ⟨e11, Finset.mem_erase.mpr ⟨e5, hr⟩⟩
                rw [hemp] at this; exact (Finset.notMem_empty r this).elim
          · rintro (rfl | rfl)
            · exact h5T
            · exact Finset.mem_of_mem_erase h11T
        have hLc_all : ∀ r ∈ S, 3 ∣ r + 1 → r ∈ ({5, 11, 41, p₀} : Finset ℕ) := by
          intro r hrS hr3
          have hrLc : r ∈ Lc := Finset.mem_filter.mpr ⟨hrS, hr3⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases e41 : r = 41
          · exact Or.inr (Or.inr (Or.inl e41))
          · by_cases ep0 : r = p₀
            · exact Or.inr (Or.inr (Or.inr ep0))
            · have hrT : r ∈ T := Finset.mem_erase.mpr ⟨ep0, Finset.mem_erase.mpr ⟨e41, hrLc⟩⟩
              rw [hT_eq] at hrT; simp only [Finset.mem_insert, Finset.mem_singleton] at hrT
              rcases hrT with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
        have hprod_exact : ∏ r ∈ Lc, F r ≤ (42 / 41) * ((114 / 113) * ((4 / 3) * (8 / 7))) := by
          rw [hsplit, hT_eq, Finset.prod_pair (by norm_num : (5 : ℕ) ≠ 11)]
          have hp' : (113 : ℚ) ≤ p₀ := by exact_mod_cast hp₀113
          have hp₀_le113 : 1 + 1 / (p₀ : ℚ) ≤ 114 / 113 := by linarith [one_div_le_one_div_of_le (by norm_num) hp']
          have hF5_le : F 5 ≤ 4 / 3 := (leaf_factor_le (by norm_num)).trans (by norm_num)
          have hF11_le : F 11 ≤ 8 / 7 := (leaf_factor_le (by norm_num)).trans (by norm_num)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hp₀_le113 (mul_le_mul hF5_le hF11_le (leaf_factor_nonneg (by norm_num)) (by norm_num))
              (mul_nonneg (leaf_factor_nonneg (by norm_num)) (leaf_factor_nonneg (by norm_num))) (by norm_num))
            (by norm_num)
        have h713 : 7 ∈ S ∧ 13 ∈ S := by
          by_contra hnot
          have hB7_52 : (if 7 ∉ S then (1 : ℚ) else if 7 ∣ 1 + 3 ^ 4 then 8 / 7 else if 13 ∉ S then 52 / 45 else 64 / 51) ≤ 52 / 45 := by
            by_cases h7S' : 7 ∈ S
            · have h13n : 13 ∉ S := fun h13S' => hnot ⟨h7S', h13S'⟩
              rw [if_neg (not_not.mpr h7S'), if_neg (by norm_num : ¬ 7 ∣ 1 + 3 ^ 4), if_pos h13n]
            · rw [if_pos h7S']; norm_num
          have hM52 : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (3 : ℚ) ^ 4) *
              ((if 7 ∉ S then (1 : ℚ) else if 7 ∣ 1 + 3 ^ 4 then 8 / 7 else if 13 ∉ S then 52 / 45 else 64 / 51) *
                (256 / 243) * (127 / 126) * (2048 / 2047)) ≤
              (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (3 : ℚ) ^ 4) *
                ((52 / 45) * (256 / 243) * (127 / 126) * (2048 / 2047)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB7_52 (by norm_num)) (by norm_num)) (by norm_num))
              (by positivity)
          have h2 := hg.trans (mul_le_mul hM52 hprod_exact (Finset.prod_nonneg hFpos) (by positivity))
          norm_num at h2
        have hsub5 : ({5, 7, 11, 13, 41} : Finset ℕ) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact h5S
          · exact h713.1
          · exact h11S
          · exact h713.2
          · exact h41S
        exact (hM4 a S ha20 h4a hsub5 ⟨p₀, hp₀S, hp₀d, hp₀24, hp₀113, hLc_all⟩
          hnot3 hS4 hSsub hSprime hbal).trans (le_max_right _ _)
      · exact (hkill_e4_2m4 rfl a S ha20 h42 hS' hbal').elim
    · exact (card_le_of_lt20 (by norm_num) (by omega) ha20 hSsub).trans (le_max_left _ _)
  have he5 : 5 ≤ e := by omega
  by_cases he42 : e % 4 = 2
  · have he6 : 6 ≤ e := by omega
    obtain ⟨M2', hM2'⟩ := h2 e he6 he42 hnosq
    refine ⟨max ((2 ^ 20 + 1) * (1 + 3 ^ e)) M2', fun a S => ?_⟩
    dsimp only
    intro ha5 ha_even hnot3 hS4 hSsub hSprime hbal
    by_cases ha20 : 20 ≤ a
    · obtain ⟨hS', hbal'⟩ := setup_pow3 he3 (by omega) hSprime hbal
      have h5c : 5 ∣ 1 + 3 ^ e := five_dvd_one_add_pow3_of_mod4_eq2 he42
      have hmod4 : a % 4 = 0 ∨ a % 4 = 2 := by obtain ⟨m, rfl⟩ := ha_even; omega
      rcases hmod4 with h40 | h42
      · have h4a : 4 ∣ a := Nat.dvd_of_mod_eq_zero h40
        have h5S : 5 ∈ S := mem_S_of_dvd_lhs3 hS' hbal' (by norm_num) (by norm_num) (by norm_num)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5c _) _)
        have hno5 : ∀ p ∈ S, p % 5 ≠ 4 := fun p hp hm =>
          core_disjoint_child3 hS' hbal' (by norm_num) (by norm_num) (by norm_num) h5c hp (by omega)
        have hseed := hseed4 a S ha20 h4a hS' hbal'
        have h7le8 : e ≤ 8 → 7 ∈ S := fun he8 => h7_of_5zc a S ha20 he5 he8 hS' hbal' h5S (Or.inr h5c) hno5
        exact (hM2' a S ha20 h4a h5S hno5 hseed h7le8 hnot3 hS4 hSsub hSprime hbal).trans (le_max_right _ _)
      · have h5seed : 5 ∣ 2 ^ a + 1 := by
          simpa using five_pow_dvd_two_pow_add_one (k := 0) h42 (one_dvd a)
        exact absurd (dvd_mul_of_dvd_left (by rw [pow_two]; exact mul_dvd_mul h5seed h5c) _)
          (no_sq_dvd_lhs3 hS' hbal' (by norm_num) (by norm_num) (by norm_num))
    · exact (card_le_of_lt20 (by omega) (by omega) ha20 hSsub).trans (le_max_left _ _)
  · obtain ⟨M1, hM1⟩ := h1 e he5 he42 hnosq
    obtain ⟨M3, hM3⟩ := h3 e he5 he42 hnosq
    refine ⟨max ((2 ^ 20 + 1) * (1 + 3 ^ e)) (max M1 M3), fun a S => ?_⟩
    dsimp only
    intro ha5 ha_even hnot3 hS4 hSsub hSprime hbal
    by_cases ha20 : 20 ≤ a
    · obtain ⟨hS', hbal'⟩ := setup_pow3 he3 (by omega) hSprime hbal
      have h7mod6 : e % 6 = 3 → 7 ∈ S ∧ ∀ p ∈ S, ¬ 7 ∣ p + 1 := fun he63 => by
        have h7c := seven_dvd_one_add_pow3_of_mod6_eq3 he63
        exact ⟨mem_S_of_dvd_lhs3 hS' hbal' (by norm_num) (by norm_num) (by norm_num)
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h7c _) _),
          fun p hp => core_disjoint_child3 hS' hbal' (by norm_num) (by norm_num) (by norm_num) h7c hp⟩
      have hmod4 : a % 4 = 0 ∨ a % 4 = 2 := by obtain ⟨m, rfl⟩ := ha_even; omega
      rcases hmod4 with h40 | h42
      · have h4a : 4 ∣ a := Nat.dvd_of_mod_eq_zero h40
        have hseed := hseed4 a S ha20 h4a hS' hbal'
        have h7_e5 : e = 5 → 7 ∈ S := fun heq5 => by
          by_contra h7n
          subst heq5
          have hg := graham_pow3 ha20 hS' hbal'
          rw [if_pos h7n] at hg
          obtain ⟨p₀, hp₀S, hp₀d, hp₀24⟩ := hseed
          set Lc := S.filter (fun r => 3 ∣ r + 1)
          let F : ℕ → ℚ := fun r =>
            if r ∣ 2 ^ a + 1 ∨ r ∣ 1 + 3 ^ 5 then 1 + 1 / (r : ℚ)
            else if r = 23 then 64 / 61
            else 2 * ((r : ℚ) + 1) / (2 * (r : ℚ) - 1)
          let G : ℕ → ℚ := fun r => 2 * ((r : ℚ) + 1) / (2 * (r : ℚ) - 1)
          have hFpos : ∀ r ∈ Lc, 0 ≤ F r := fun r hr =>
            leaf_factor_nonneg (hS' r (Finset.mem_filter.mp hr).1).1.two_le
          have hp₀Lc : p₀ ∈ Lc := Finset.mem_filter.mpr ⟨hp₀S, by omega⟩
          have hFp₀ : F p₀ = 1 + 1 / (p₀ : ℚ) := by
            have hc : p₀ ∣ 2 ^ a + 1 ∨ p₀ ∣ 1 + 3 ^ 5 := Or.inl hp₀d
            change (if p₀ ∣ 2 ^ a + 1 ∨ p₀ ∣ 1 + 3 ^ 5 then 1 + 1 / (p₀ : ℚ) else _) = _
            rw [if_pos hc]
          have hsplit : ∏ r ∈ Lc, F r = (1 + 1 / (p₀ : ℚ)) * ∏ r ∈ Lc.erase p₀, F r := by
            rw [← Finset.mul_prod_erase Lc F hp₀Lc, hFp₀]
          have hsum := sum_fac3_le_e (Finset.filter_subset (fun r => 3 ∣ r + 1) S) hS' hbal'
          by_cases hp17 : p₀ = 17
          · have hsum_er : ∑ r ∈ Lc.erase p₀, (r + 1).factorization 3 ≤ 3 := by
              rw [← Finset.add_sum_erase Lc _ hp₀Lc] at hsum
              have h2 : 2 ≤ (p₀ + 1).factorization 3 := by
                rw [hp17]; exact ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
              omega
            have hcard_er : (Lc.erase p₀).card ≤ 3 :=
              card_le_of_sum_fac3 (fun r hr => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2) hsum_er
            have her_le : ∏ r ∈ Lc.erase p₀, F r ≤ (∏ r ∈ ({5, 11, 23} : Finset ℕ), G r) * (20 / 19 : ℚ) ^ (3 - 3) := by
              refine prod_split_small_tail (A := {5, 11, 23}) (B := 3) hcard_er (by decide)
                (fun r hr => hFpos r (Finset.mem_of_mem_erase hr))
                (fun r hr => leaf_factor_le (hS' r (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).1).1.two_le)
                (fun x hx => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;> (dsimp [G]; norm_num))
                (by norm_num)
                (fun r hr hrn => by
                  have hrS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).1
                  have hrne17 : r ≠ 17 := hp17 ▸ (Finset.mem_erase.mp hr).1
                  have hcas := prime_mod3_cases (hS' r hrS).1 (hS' r hrS).2.1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
                  have hr29 : 29 ≤ r := by
                    have h5n : r ≠ 5 := fun h => hrn (by subst h; decide)
                    have h11n : r ≠ 11 := fun h => hrn (by subst h; decide)
                    have h23n : r ≠ 23 := fun h => hrn (by subst h; decide)
                    omega
                  exact (one_step_anti (by norm_num) hr29).trans (by norm_num))
            have hAval : ∏ r ∈ ({5, 11, 23} : Finset ℕ), G r = (4 / 3) * (8 / 7) * (16 / 15) := by
              rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
              dsimp [G]; norm_num
            rw [hAval, Nat.sub_self, pow_zero, mul_one] at her_le
            have hprod_le : ∏ r ∈ Lc, F r ≤ (18 / 17) * ((4 / 3) * (8 / 7) * (16 / 15)) := by
              rw [hsplit]
              exact mul_le_mul (by rw [hp17]; norm_num) her_le
                (Finset.prod_nonneg fun r hr => hFpos r (Finset.mem_of_mem_erase hr)) (by norm_num)
            have h2 := hg.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))
            norm_num at h2
          · have hp41 : 41 ≤ p₀ := by omega
            have hsum_er : ∑ r ∈ Lc.erase p₀, (r + 1).factorization 3 ≤ 4 := by
              rw [← Finset.add_sum_erase Lc _ hp₀Lc] at hsum
              have h1 : 1 ≤ (p₀ + 1).factorization 3 :=
                ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (Nat.succ_ne_zero p₀)).mp
                  (by simpa only [pow_one] using (Finset.mem_filter.mp hp₀Lc).2)
              omega
            have hcard_er : (Lc.erase p₀).card ≤ 4 :=
              card_le_of_sum_fac3 (fun r hr => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2) hsum_er
            have her_le : ∏ r ∈ Lc.erase p₀, F r ≤ (∏ r ∈ ({5, 11, 17, 23} : Finset ℕ), G r) * (20 / 19 : ℚ) ^ (4 - 4) := by
              refine prod_split_small_tail (A := {5, 11, 17, 23}) (B := 4) hcard_er (by decide)
                (fun r hr => hFpos r (Finset.mem_of_mem_erase hr))
                (fun r hr => leaf_factor_le (hS' r (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).1).1.two_le)
                (fun x hx => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl | rfl <;> (dsimp [G]; norm_num))
                (by norm_num)
                (fun r hr hrn => by
                  have hrS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).1
                  have hcas := prime_mod3_cases (hS' r hrS).1 (hS' r hrS).2.1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
                  have hr29 : 29 ≤ r := by
                    have h5n : r ≠ 5 := fun h => hrn (by subst h; decide)
                    have h11n : r ≠ 11 := fun h => hrn (by subst h; decide)
                    have h17n : r ≠ 17 := fun h => hrn (by subst h; decide)
                    have h23n : r ≠ 23 := fun h => hrn (by subst h; decide)
                    omega
                  exact (one_step_anti (by norm_num) hr29).trans (by norm_num))
            have hAval : ∏ r ∈ ({5, 11, 17, 23} : Finset ℕ), G r = (4 / 3) * (8 / 7) * (12 / 11) * (16 / 15) := by
              rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                Finset.prod_insert (by decide), Finset.prod_singleton]
              dsimp [G]; norm_num
            rw [hAval, Nat.sub_self, pow_zero, mul_one] at her_le
            have hp₀_le41 : 1 + 1 / (p₀ : ℚ) ≤ 42 / 41 := by
              have hp' : (41 : ℚ) ≤ p₀ := by exact_mod_cast hp41
              linarith [one_div_le_one_div_of_le (by norm_num) hp']
            have hprod_le : ∏ r ∈ Lc, F r ≤ (42 / 41) * ((4 / 3) * (8 / 7) * (12 / 11) * (16 / 15)) := by
              rw [hsplit]
              exact mul_le_mul hp₀_le41 her_le
                (Finset.prod_nonneg fun r hr => hFpos r (Finset.mem_of_mem_erase hr)) (by norm_num)
            have h2 := hg.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))
            norm_num at h2
        exact (hM3 a S ha20 h4a hseed h7mod6 h7_e5 hnot3 hS4 hSsub hSprime hbal).trans
          ((le_max_right M1 M3).trans (le_max_right _ _))
      · have h5seed : 5 ∣ 2 ^ a + 1 := by
          simpa using five_pow_dvd_two_pow_add_one (k := 0) h42 (one_dvd a)
        have hnot5a : ¬ 5 ∣ a := fun h5a => by
          have h25 : 5 ^ 2 ∣ 2 ^ a + 1 := five_pow_dvd_two_pow_add_one (k := 1) h42 (by simpa using h5a)
          exact no_sq_dvd_lhs3 hS' hbal' (by norm_num) (by norm_num) (by norm_num)
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h25 _) _)
        have h5S : 5 ∈ S := mem_S_of_dvd_lhs3 hS' hbal' (by norm_num) (by norm_num) (by norm_num)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5seed _) _)
        have hno5 : ∀ p ∈ S, p % 5 ≠ 4 := fun p hp hm =>
          seed_disjoint_child3 hS' hbal' (by norm_num) (by norm_num) (by norm_num) h5seed hp (by omega)
        have h7le8 : e ≤ 8 → 7 ∈ S := fun he8 => h7_of_5zc a S ha20 he5 he8 hS' hbal' h5S (Or.inl h5seed) hno5
        exact (hM1 a S ha20 h42 hnot5a h5S hno5 h7mod6 h7le8 hnot3 hS4 hSsub hSprime hbal).trans
          ((le_max_left M1 M3).trans (le_max_right _ _))
    · exact (card_le_of_lt20 (by omega) (by omega) ha20 hSsub).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H1_R1_H1_R1
