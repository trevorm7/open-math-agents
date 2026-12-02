import OMAStatements.S_mo_417348
import Mathlib

namespace MO417348Proof

open MeasureTheory OMA.S_mo_417348

private noncomputable def gauss3 (u : Space) : ℝ :=
  Real.exp (-(u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2))

private lemma gauss3_pos (u : Space) : 0 < gauss3 u := Real.exp_pos _

private lemma continuous_gauss3 : Continuous gauss3 :=
  Real.continuous_exp.comp
    (((continuous_apply 0).pow 2 |>.add ((continuous_apply 1).pow 2) |>.add ((continuous_apply 2).pow 2)).neg)

private lemma gauss3_eq_prod (u : Space) :
    gauss3 u = Real.exp (-(u 0 ^ 2)) * Real.exp (-(u 1 ^ 2)) * Real.exp (-(u 2 ^ 2)) := by
  unfold gauss3
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma integrable_gauss3 : Integrable gauss3 volume := by
  have h1 : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) volume := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  have h2_prod : Integrable (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2)) * Real.exp (-(p.2 ^ 2))) volume :=
    h1.mul_prod h1
  have h2 : Integrable (fun v : Fin 2 → ℝ => Real.exp (-(v 0 ^ 2)) * Real.exp (-(v 1 ^ 2))) volume :=
    (volume_preserving_finTwoArrow ℝ).integrable_comp_emb
      (MeasurableEquiv.finTwoArrow).measurableEmbedding |>.mpr h2_prod
  have h3_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      Real.exp (-(p.1 ^ 2)) * (Real.exp (-(p.2 0 ^ 2)) * Real.exp (-(p.2 1 ^ 2)))) volume :=
    h1.mul_prod h2
  have h3 : Integrable (fun u : Space =>
      Real.exp (-(u 0 ^ 2)) * (Real.exp (-(u 1 ^ 2)) * Real.exp (-(u 2 ^ 2)))) volume := by
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).measurableEmbedding |>.mpr h3_prod
    refine hmp.congr (Filter.Eventually.of_forall fun u => ?_)
    rfl
  refine h3.congr (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [gauss3_eq_prod, mul_assoc]

private lemma integral_gauss3_mul_arctan_eq_zero :
    ∫ u : Space, gauss3 u * Real.arctan (u 0) = 0 := by
  have hmeas : MeasurePreserving (fun u : Space => -u) volume volume :=
    Measure.measurePreserving_neg volume
  have heq : ∫ u : Space, gauss3 (-u) * Real.arctan ((-u) 0) =
      ∫ u : Space, gauss3 u * Real.arctan (u 0) :=
    hmeas.integral_comp (MeasurableEquiv.neg Space).measurableEmbedding
      (fun u => gauss3 u * Real.arctan (u 0))
  have hneg : ∀ u : Space, gauss3 (-u) * Real.arctan ((-u) 0) = -(gauss3 u * Real.arctan (u 0)) := by
    intro u
    have hg : gauss3 (-u) = gauss3 u := by
      unfold gauss3; simp [Pi.neg_apply]
    rw [hg, Pi.neg_apply, Real.arctan_neg, mul_neg]
  simp_rw [hneg, integral_neg] at heq
  linarith

private lemma integrable_gauss3_div :
    Integrable (fun u : Space => gauss3 u * (1 + u 0 ^ 2)⁻¹) volume := by
  refine integrable_gauss3.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
  · exact (continuous_gauss3.mul
      ((continuous_const.add ((continuous_apply 0).pow 2)).inv₀ fun u =>
        ne_of_gt (by dsimp only [Pi.add_apply, Pi.pow_apply]; positivity))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by have := gauss3_pos u; positivity)]
    have hle : (1 + u 0 ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (u 0)])
    nlinarith [gauss3_pos u]

private lemma integral_gauss3_div_pos :
    0 < ∫ u : Space, gauss3 u * (1 + u 0 ^ 2)⁻¹ := by
  have hpos : ∀ u : Space, 0 < gauss3 u * (1 + u 0 ^ 2)⁻¹ := fun u => by
    have := gauss3_pos u; positivity
  rw [integral_pos_iff_support_of_nonneg (fun u => (hpos u).le) integrable_gauss3_div]
  have hsupp : Function.support (fun u : Space => gauss3 u * (1 + u 0 ^ 2)⁻¹) = Set.univ := by
    ext u
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (hpos u).ne'
  rw [hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

private theorem mo_417348_disproof :
    ¬ (∀ (k : Space → Space → ℝ) (v : Space → Space), (∀ x t, 0 < k x t) →
        ∃ F : (Space → ℝ) → (Space → ℝ), ∀ f : Space → ℝ,
          ContDiff ℝ ⊤ f → (∀ x, 0 < f x) →
          (∀ x, Integrable (fun t => k x t * f (x - t))) →
          (∀ x, Integrable (fun t => k x t * direction v f (x - t))) →
          F (transform k f) = transform k (direction v f)) := by
  intro hmain
  let k : Space → Space → ℝ := fun x t => gauss3 (x - t)
  let v : Space → Space := fun _ => Pi.single 0 1
  obtain ⟨F, hF⟩ := hmain k v (fun x t => gauss3_pos (x - t))
  let f1 : Space → ℝ := fun _ => 2
  let f2 : Space → ℝ := fun u => 2 + Real.arctan (u 0)
  have hf1_smooth : ContDiff ℝ ⊤ f1 := contDiff_const
  have hf2_smooth : ContDiff ℝ ⊤ f2 :=
    contDiff_const.add (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ (0 : Fin 3)))
  have hf1_pos : ∀ u, 0 < f1 u := fun _ => by norm_num
  have hf2_pos : ∀ u, 0 < f2 u := fun u => by
    have h1 : -(Real.pi / 2) < Real.arctan (u 0) := Real.neg_pi_div_two_lt_arctan (u 0)
    have h2 : Real.pi < 4 := Real.pi_lt_four
    dsimp only [f2]
    linarith
  have hdir1 : ∀ u, direction v f1 u = 0 := fun u => by
    unfold direction
    exact deriv_const 0 (2 : ℝ)
  have hdir2 : ∀ u, direction v f2 u = (1 + u 0 ^ 2)⁻¹ := fun u => by
    unfold direction
    have hfun : (fun s : ℝ => f2 (u + s • v u)) = (fun s : ℝ => 2 + Real.arctan (u 0 + s)) := by
      ext s; simp [f2, v]
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ => 2 + Real.arctan (u 0 + s)) (1 + (u 0 + 0) ^ 2)⁻¹ 0 := by
      have h1 : HasDerivAt (fun s : ℝ => u 0 + s) 1 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).const_add (u 0)
      have h2 := (Real.hasDerivAt_arctan (u 0 + 0)).comp 0 h1
      simpa using h2.const_add (2 : ℝ)
    simpa using hd.deriv
  have htrans_sub : ∀ (g : Space → ℝ) (x : Space),
      transform k g x = ∫ u : Space, gauss3 u * g u := by
    intro g x
    unfold transform
    have h1 : (fun t : Space => k x t * g (x - t)) = (fun t : Space => gauss3 (x - t) * g (x - t)) := rfl
    rw [h1]
    exact integral_sub_left_eq_self (fun u => gauss3 u * g u) volume x
  have hint_sub : ∀ (g : Space → ℝ) (x : Space),
      Integrable (fun u : Space => gauss3 u * g u) volume →
      Integrable (fun t : Space => k x t * g (x - t)) volume := by
    intro g x hg
    exact hg.comp_sub_left x
  have hint_f1 : Integrable (fun u : Space => gauss3 u * f1 u) volume := integrable_gauss3.mul_const 2
  have hint_f2 : Integrable (fun u : Space => gauss3 u * f2 u) volume := by
    refine integrable_gauss3.mul_const 4 |>.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
    · exact (continuous_gauss3.mul hf2_smooth.continuous).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gauss3_pos u).le (hf2_pos u).le)]
      have h1 : Real.arctan (u 0) < Real.pi / 2 := Real.arctan_lt_pi_div_two (u 0)
      have h2 : Real.pi < 4 := Real.pi_lt_four
      have hle : f2 u ≤ 4 := by dsimp only [f2]; linarith
      nlinarith [gauss3_pos u]
  have hint_d1 : Integrable (fun u : Space => gauss3 u * direction v f1 u) volume := by
    simp_rw [hdir1, mul_zero]; exact integrable_zero _ _ _
  have hint_d2 : Integrable (fun u : Space => gauss3 u * direction v f2 u) volume := by
    simp_rw [hdir2]
    exact integrable_gauss3_div
  have hF1 := hF f1 hf1_smooth hf1_pos (fun x => hint_sub f1 x hint_f1) (fun x => hint_sub _ x hint_d1)
  have hF2 := hF f2 hf2_smooth hf2_pos (fun x => hint_sub f2 x hint_f2) (fun x => hint_sub _ x hint_d2)
  have hTeq : transform k f1 = transform k f2 := by
    ext x
    rw [htrans_sub, htrans_sub]
    have hsplit : (fun u : Space => gauss3 u * f2 u) =
        (fun u : Space => gauss3 u * f1 u + gauss3 u * Real.arctan (u 0)) := by
      ext u; dsimp only [f1, f2]; ring
    have hint_arc : Integrable (fun u : Space => gauss3 u * Real.arctan (u 0)) volume := by
      refine integrable_gauss3.mul_const 2 |>.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
      · exact (continuous_gauss3.mul (Real.continuous_arctan.comp (continuous_apply 0))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss3_pos u)]
        have h1 : |Real.arctan (u 0)| ≤ 2 := by
          rw [abs_le]
          have ha := Real.neg_pi_div_two_lt_arctan (u 0)
          have hb := Real.arctan_lt_pi_div_two (u 0)
          have hp := Real.pi_lt_four
          exact ⟨by linarith, by linarith⟩
        nlinarith [gauss3_pos u]
    rw [hsplit, integral_add hint_f1 hint_arc, integral_gauss3_mul_arctan_eq_zero, add_zero]
  have hDeq : transform k (direction v f1) 0 = transform k (direction v f2) 0 := by
    have h := congrFun (hF1.symm.trans (congrArg F hTeq) |>.trans hF2) 0
    exact h
  rw [htrans_sub, htrans_sub] at hDeq
  simp_rw [hdir1, hdir2, mul_zero, integral_zero] at hDeq
  linarith [integral_gauss3_div_pos]

end MO417348Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417348.main) :=
  MO417348Proof.mo_417348_disproof
