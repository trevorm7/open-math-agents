import OMAStatements.S_mo_483191
import Mathlib

namespace MO483191Proof

open MeasureTheory Set
open scoped FourierTransform

private lemma integral_comp_neg_real (F : ℝ → ℝ) :
    ∫ x : ℝ, F (-x) = ∫ x : ℝ, F x :=
  (Measure.measurePreserving_neg volume).integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding F

private lemma fourier_ofReal_re_im {f : ℝ → ℝ} (heven : Function.Even f) (hf : Integrable f)
    (t : ℝ) :
    (𝓕 (fun y => (f y : ℂ)) t).im = 0 ∧
    (𝓕 (fun y => (f y : ℂ)) t).re = ∫ y, f y * Real.cos (2 * Real.pi * y * t) := by
  let g : ℝ → ℂ := fun y => (f y : ℂ)
  have hg_int : Integrable g := Complex.ofRealCLM.integrable_comp hf
  have hconv : Integrable (fun y : ℝ => Complex.exp (↑(-2 * Real.pi * (t * y)) * Complex.I) * g y) := by
    have h1 := (Real.fourierIntegral_convergent_iff (f := g) t).mpr hg_int
    simpa only [smul_eq_mul, Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply,
      conj_trivial, mul_neg, neg_mul] using h1
  have hfour : 𝓕 g t = ∫ y : ℝ, Complex.exp (↑(-2 * Real.pi * (t * y)) * Complex.I) * g y := by
    rw [Real.fourier_eq']
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have him_eq : (𝓕 g t).im = ∫ y : ℝ, -(f y * Real.sin (2 * Real.pi * (t * y))) := by
    rw [hfour, ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hconv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Complex.imCLM_apply, g, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rw [show -2 * Real.pi * (t * y) = -(2 * Real.pi * (t * y)) by ring, Real.sin_neg]
    ring
  have him_zero : (𝓕 g t).im = 0 := by
    rw [him_eq, integral_neg]
    have hodd : ∫ y : ℝ, f y * Real.sin (2 * Real.pi * (t * y)) =
        -(∫ y : ℝ, f y * Real.sin (2 * Real.pi * (t * y))) := by
      conv_lhs => rw [← integral_comp_neg_real (fun y : ℝ => f y * Real.sin (2 * Real.pi * (t * y)))]
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [heven y, mul_neg, mul_neg, Real.sin_neg, mul_neg]
    linarith
  have hre_eq : (𝓕 g t).re = ∫ y : ℝ, f y * Real.cos (2 * Real.pi * y * t) := by
    rw [hfour, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hconv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Complex.reCLM_apply, g, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [show -2 * Real.pi * (t * y) = -(2 * Real.pi * y * t) by ring, Real.cos_neg, mul_comm]
  exact ⟨him_zero, hre_eq⟩

private lemma integral_Iic_zero_eq_half {h : ℝ → ℝ} (hh : Integrable h)
    (heven : ∀ t, h (-t) = h t) :
    ∫ t in Iic (0 : ℝ), h t = (∫ t, h t) / 2 := by
  have hunion : (∫ t in Iic (0 : ℝ), h t) + ∫ t in Ioi (0 : ℝ), h t = ∫ t, h t := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hh.integrableOn hh.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hsym : ∫ t in Ioi (0 : ℝ), h t = ∫ t in Iio (0 : ℝ), h t := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio]
    rw [← integral_comp_neg_real ((Ioi (0 : ℝ)).indicator h)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t < 0
    · have h1 : -t ∈ Ioi (0 : ℝ) := by simp [ht]
      have h2 : t ∈ Iio (0 : ℝ) := ht
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2, heven t]
    · have h1 : -t ∉ Ioi (0 : ℝ) := by simp [ht]
      have h2 : t ∉ Iio (0 : ℝ) := ht
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hiio : ∫ t in Iio (0 : ℝ), h t = ∫ t in Iic (0 : ℝ), h t :=
    setIntegral_congr_set Iio_ae_eq_Iic
  linarith

private lemma integral_Ioc_neg_eq {h : ℝ → ℝ} (heven : ∀ t, h (-t) = h t) (x : ℝ) :
    ∫ t in Ioc (-x) 0, h t = ∫ t in Ioc 0 x, h t := by
  have h1 : ∫ t in Ioc (-x) 0, h t = ∫ t in Ico 0 x, h t := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ico]
    rw [← integral_comp_neg_real ((Ioc (-x) 0).indicator h)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ico 0 x
    · have hneg : -t ∈ Ioc (-x) 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simp [Set.indicator_of_mem hneg, Set.indicator_of_mem ht, heven t]
    · have hneg : -t ∉ Ioc (-x) 0 := by
        intro hmem
        exact ht ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      simp [Set.indicator_of_notMem hneg, Set.indicator_of_notMem ht]
  rw [h1, integral_Ico_eq_integral_Ioc]

private lemma integral_cos_Ioc_eq_sineKernel {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    ∫ t in Ioc 0 x, Real.cos (2 * Real.pi * y * t) = OMA.S_mo_483191.sineKernel x y := by
  rw [← intervalIntegral.integral_of_le hx]
  unfold OMA.S_mo_483191.sineKernel
  by_cases hy : y = 0
  · subst hy
    simp
  · rw [if_neg hy]
    have hc : 2 * Real.pi * y ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hy
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun s => Real.sin (2 * Real.pi * y * s) / (2 * Real.pi * y))
          (Real.cos (2 * Real.pi * y * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s => 2 * Real.pi * y * s) (2 * Real.pi * y) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi * y)
      have h2 := h1.sin.div_const (2 * Real.pi * y)
      rwa [mul_div_cancel_right₀ _ hc] at h2
    have hint : IntervalIntegrable (fun t => Real.cos (2 * Real.pi * y * t)) volume 0 x :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp

private lemma integral_Ioc_fourier_re {f : ℝ → ℝ} (heven : Function.Even f) (hf : Integrable f)
    {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Ioc 0 x, (𝓕 (fun y => (f y : ℂ)) t).re =
      ∫ y, f y * OMA.S_mo_483191.sineKernel x y := by
  have hre : ∀ t, (𝓕 (fun y => (f y : ℂ)) t).re = ∫ y, f y * Real.cos (2 * Real.pi * y * t) :=
    fun t => (fourier_ofReal_re_im heven hf t).2
  simp_rw [hre]
  let μ : Measure ℝ := volume.restrict (Ioc 0 x)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hprod : Integrable (Function.uncurry fun t y : ℝ => f y * Real.cos (2 * Real.pi * y * t))
      (μ.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * ‖f p.2‖) (μ.prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod hf.norm
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun t y : ℝ => f y * Real.cos (2 * Real.pi * y * t)) (μ.prod volume) := by
      have hf2 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2) (μ.prod volume) :=
        hf.aestronglyMeasurable.comp_snd
      have hcos : Continuous (fun p : ℝ × ℝ => Real.cos (2 * Real.pi * p.2 * p.1)) :=
        Real.continuous_cos.comp ((continuous_const.mul continuous_snd).mul continuous_fst)
      exact hf2.mul hcos.aestronglyMeasurable
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, one_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hswap := MeasureTheory.integral_integral_swap hprod
  change (∫ t, ∫ y, f y * Real.cos (2 * Real.pi * y * t) ∂volume ∂μ) = _
  rw [hswap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [integral_const_mul, integral_cos_Ioc_eq_sineKernel hx y]

private theorem mo_483191_proof :
    ∀ (f : ℝ → ℝ), Function.Even f → Continuous f →
      Integrable f → Integrable (𝓕 (fun y => (f y : ℂ))) →
      (∀ t : ℝ, (𝓕 (fun y => (f y : ℂ)) t).im = 0) ∧
      ((∀ x : ℝ, 0 ≤ ∫ t in Iic x, (𝓕 (fun y => (f y : ℂ)) t).re) ↔
      (∀ x : ℝ, 0 ≤ x → |∫ y, f y * OMA.S_mo_483191.sineKernel x y| ≤ f 0 / 2)) := by
  intro f heven hcont hf hFf
  refine ⟨fun t => (fourier_ofReal_re_im heven hf t).1, ?_⟩
  let g : ℝ → ℂ := fun y => (f y : ℂ)
  let h : ℝ → ℝ := fun t => (𝓕 g t).re
  have hg_int : Integrable g := Complex.ofRealCLM.integrable_comp hf
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp hcont
  have hh_int : Integrable h := Complex.reCLM.integrable_comp hFf
  have hh_even : ∀ t, h (-t) = h t := by
    intro t
    dsimp only [h, g]
    rw [(fourier_ofReal_re_im heven hf (-t)).2, (fourier_ofReal_re_im heven hf t).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [mul_neg, Real.cos_neg]
  have htot : ∫ t, h t = f 0 := by
    have hinv : 𝓕⁻ (𝓕 g) 0 = g 0 := hg_int.fourierInv_fourier_eq hFf hg_cont.continuousAt
    have hinv_eq : 𝓕⁻ (𝓕 g) 0 = ∫ t, 𝓕 g t := by
      rw [Real.fourierInv_eq']
      simp
    have hre_int : ∫ t, h t = (∫ t, 𝓕 g t).re := by
      simpa [h, g] using ContinuousLinearMap.integral_comp_comm Complex.reCLM hFf
    rw [hre_int, ← hinv_eq, hinv]
    rfl
  have hhalf : ∫ t in Iic (0 : ℝ), h t = f 0 / 2 := by
    rw [integral_Iic_zero_eq_half hh_int hh_even, htot]
  have hpos_eq : ∀ x : ℝ, 0 ≤ x →
      ∫ t in Iic x, h t = f 0 / 2 + ∫ y, f y * OMA.S_mo_483191.sineKernel x y := by
    intro x hx
    have hsplit : Iic x = Iic 0 ∪ Ioc 0 x := (Iic_union_Ioc_eq_Iic hx).symm
    rw [hsplit, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hh_int.integrableOn hh_int.integrableOn, hhalf, integral_Ioc_fourier_re heven hf hx]
  have hneg_eq : ∀ x : ℝ, 0 ≤ x →
      ∫ t in Iic (-x), h t = f 0 / 2 - ∫ y, f y * OMA.S_mo_483191.sineKernel x y := by
    intro x hx
    have hsplit : Iic (0 : ℝ) = Iic (-x) ∪ Ioc (-x) 0 :=
      (Iic_union_Ioc_eq_Iic (by linarith)).symm
    have hsum : (∫ t in Iic (-x), h t) + ∫ t in Ioc (-x) 0, h t = f 0 / 2 := by
      rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hh_int.integrableOn hh_int.integrableOn, ← hsplit, hhalf]
    rw [integral_Ioc_neg_eq hh_even x, integral_Ioc_fourier_re heven hf hx] at hsum
    linarith
  constructor
  · intro hall x hx
    have h1 := hall x
    have h2 := hall (-x)
    rw [hpos_eq x hx] at h1
    rw [hneg_eq x hx] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hbound x
    rcases le_or_gt 0 x with hx | hx
    · rw [hpos_eq x hx]
      have hb := abs_le.mp (hbound x hx)
      linarith
    · have hu : 0 ≤ -x := by linarith
      have hx' : x = -(-x) := by ring
      rw [hx', hneg_eq (-x) hu]
      have hb := abs_le.mp (hbound (-x) hu)
      linarith

end MO483191Proof

theorem OMA.solution : type_of% @OMA.S_mo_483191.main :=
  MO483191Proof.mo_483191_proof
