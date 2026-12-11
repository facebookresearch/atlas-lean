/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.GaussianPersistence
import MathlibExt.Probability.Distributions.ClampedLaw
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! # Tests for Gaussian persistence: constant and rotating Gaussian processes -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal Topology

namespace MathlibExtTest.Probability.GaussianPersistence

private noncomputable abbrev G := gaussianReal 0 1
private noncomputable abbrev P := G.prod G
private abbrev plane := ℝ × ℝ
private noncomputable def wave (t : ℝ≥0) (w : plane) := cos t * w.1 + sin t * w.2

private lemma gaussian_wave : IsGaussianProcess wave P := by
  have h : HasGaussianLaw (id : plane → plane) P := ⟨aemeasurable_id, by simpa using
    (inferInstance : IsGaussian P)⟩
  refine ⟨fun I ↦ ?_⟩
  let L (i : I) : plane →L[ℝ] ℝ :=
    cos (i : ℝ≥0) • ContinuousLinearMap.fst ℝ ℝ ℝ + sin (i : ℝ≥0) • ContinuousLinearMap.snd ℝ ℝ ℝ
  exact h.map (ContinuousLinearMap.pi L)

private lemma continuous_wave (w : plane) : Continuous (fun t ↦ wave t w) := by
  unfold wave; fun_prop

private lemma law_x : HasLaw (Prod.fst : plane → ℝ) G P := measurePreserving_fst.hasLaw
private lemma law_y : HasLaw (Prod.snd : plane → ℝ) G P := measurePreserving_snd.hasLaw

private lemma centered_wave (t : ℝ≥0) : P[wave t] = 0 := by
  have hx := law_x.hasGaussianLaw.integrable
  have hy := law_y.hasGaussianLaw.integrable
  simp only [wave, integral_add (hx.const_mul _) (hy.const_mul _), integral_const_mul,
    law_x.integral_eq, law_y.integral_eq, integral_id_gaussianReal, mul_zero, add_zero]

private lemma cov_wave (s t : ℝ≥0) : cov[wave s, wave t; P] = cos ((s : ℝ) - t) := by
  have hx := law_x.hasGaussianLaw.memLp_two
  have hy := law_y.hasGaussianLaw.memLp_two
  have hi : IndepFun (Prod.fst : plane → ℝ) Prod.snd P :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hxx : cov[Prod.fst, Prod.fst; P] = 1 := by
    rw [covariance_self measurable_fst.aemeasurable, law_x.variance_eq, variance_id_gaussianReal]
    rfl
  have hyy : cov[Prod.snd, Prod.snd; P] = 1 := by
    rw [covariance_self measurable_snd.aemeasurable, law_y.variance_eq, variance_id_gaussianReal]
    rfl
  change cov[(cos (s : ℝ) • Prod.fst + sin (s : ℝ) • Prod.snd),
    (cos (t : ℝ) • Prod.fst + sin (t : ℝ) • Prod.snd); P] = _
  rw [covariance_add_left (hx.const_smul _) (hy.const_smul _)
    ((hx.const_smul _).add (hy.const_smul _))]
  simp only [covariance_smul_left, covariance_add_right hx (hx.const_smul _) (hy.const_smul _),
    covariance_add_right hy (hx.const_smul _) (hy.const_smul _), covariance_smul_right,
    hxx, hyy, hi.covariance_eq_zero hx hy, hi.symm.covariance_eq_zero hy hx, mul_one,
    mul_zero, add_zero, zero_add, cos_sub]

private lemma var_wave : Var[wave 0; P] = 1 := by
  rw [← covariance_self (gaussian_wave.aemeasurable _), cov_wave]; simp

private lemma shift_wave (a s t : ℝ≥0) :
    cov[wave (a + s), wave (a + t); P] = cov[wave s, wave t; P] := by
  rw [cov_wave, cov_wave, NNReal.coe_add, NNReal.coe_add]; congr 1; ring

private noncomputable abbrev quarter : ℝ≥0 := ⟨π / 2, by positivity⟩
private noncomputable abbrev halfTurn : ℝ≥0 := ⟨π, pi_pos.le⟩

-- Over a quarter turn, every value is a nonnegative linear combination of the two endpoints.
private lemma quarter_mass : persistenceProbability wave P quarter = (1 / 2 : ℝ≥0∞) ^ 2 := by
  have he : {w : plane | ∀ t ≤ quarter, wave t w ≤ 0} = Iic 0 ×ˢ Iic 0 := by
    ext w
    constructor
    · intro h
      exact ⟨by simpa [wave] using h 0 bot_le,
        by simpa [wave, show (quarter : ℝ) = π / 2 from rfl] using h quarter le_rfl⟩
    · rintro ⟨hx, hy⟩ t ht
      have hh : (t : ℝ) ≤ π / 2 := ht
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (cos_nonneg_of_mem_Icc ⟨by linarith [t.2, pi_pos], hh⟩) hx)
        (mul_nonpos_of_nonneg_of_nonpos (sin_nonneg_of_mem_Icc ⟨t.2, by linarith [pi_pos]⟩) hy)
  rw [persistenceProbability, he, Measure.prod_prod, gaussianReal_Iic_mean_eq_half 0 one_ne_zero,
    pow_two]

-- The same two-coordinate Gaussian law gives a quarter probability on any translated window,
-- for the opposite sign as well as the sign in the definition.
example (a : ℝ≥0) :
    P {w | ∀ s ∈ Icc a (a + quarter), wave s w ≤ 0} = (1 / 2 : ℝ≥0∞) ^ 2 ∧
      P {w | 0 ≤ ⨅ t : Iic quarter, wave t w} = (1 / 2 : ℝ≥0∞) ^ 2 := by
  have hc := ae_of_all P continuous_wave
  have hs := gaussian_wave.persistence_stationary centered_wave var_wave shift_wave hc a quarter
  have he := gaussian_wave.persistence_eq_extrema centered_wave hc quarter
  exact ⟨hs.1.trans quarter_mass, he.2.2.symm.trans quarter_mass⟩

-- Monitoring finitely many locations from any dense sequence recovers the quarter mass.
example {d : ℕ → Iic quarter} (hd : DenseRange d) :
    Tendsto (fun n : ℕ ↦ P {w | ∀ i ≤ n, wave (d i) w ≤ 0}) atTop
      (𝓝 ((1 / 2 : ℝ≥0∞) ^ 2)) := by
  rw [← quarter_mass]
  exact tendsto_persistenceProbability_of_dense gaussian_wave.aemeasurable
    (ae_of_all P continuous_wave) hd

-- At half a turn the endpoint values are opposites: survival forces the first coordinate to zero.
example : HasPersistenceExponent wave P ⊤ := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop halfTurn] with T hT
  have hzero : persistenceProbability wave P T = 0 := by
    refine measure_mono_null (t := {w : plane | w.1 = 0}) (fun w hw ↦ ?_) ?_
    · have h₁ := hw 0 bot_le
      have h₂ := hw halfTurn hT
      simp [wave, show (halfTurn : ℝ) = π from rfl] at h₁ h₂
      exact le_antisymm h₁ h₂
    · have : NullSingletonClass G := nullSingletonClass_gaussianReal one_ne_zero
      exact (law_x.measure_eq (measurableSet_singleton (0 : ℝ))).trans (measure_singleton 0)
  simp [hzero, ENNReal.top_div_of_ne_top]

-- A random constant path has persistence one half, hence exponent zero, not infinity.
example : HasPersistenceExponent (fun _ : ℝ≥0 ↦ id) G 0 := by
  have hp (T : ℝ≥0) : persistenceProbability (fun _ : ℝ≥0 ↦ id) G T = 1 / 2 := by
    have h : {w : ℝ | ∀ t ≤ T, id w ≤ 0} = Iic 0 := by
      ext w; exact ⟨fun hx ↦ hx T le_rfl, fun hx _ _ ↦ hx⟩
    rw [persistenceProbability, h, gaussianReal_Iic_mean_eq_half 0 one_ne_zero]
  unfold HasPersistenceExponent
  simp only [hp]
  have hfin : (-(ENNReal.log (1 / 2))).toENNReal ≠ ⊤ := by simp
  simpa only [ENNReal.div_top, id_eq] using (ENNReal.Tendsto.div tendsto_const_nhds
    (Or.inr ENNReal.top_ne_zero) (ENNReal.tendsto_coe_nhds_top.2 tendsto_id) (Or.inr hfin))

end MathlibExtTest.Probability.GaussianPersistence
