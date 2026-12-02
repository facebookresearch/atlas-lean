/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ImportanceSampling
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for importance sampling

The zero variance of the optimal instrumental density when `h f ≥ 0`, Monte Carlo integration of a
signed function, and the counterexample showing that the claim of the CDIS course (Probabilités V,
"Echantillonnage d'importance") that `g` can be chosen without restriction is false: the
instrumental density must be positive where the integrand is not zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set MathlibExt.Probability.ImportanceSampling

namespace MathlibExtTest.Probability.ImportanceSampling

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- Use: when `h f ≥ 0`, the optimal instrumental density gives one estimator term, and so the
estimator, zero variance. -/
example {f h : α → ℝ} (hfm : Measurable f) (hhm : Measurable h)
    (hint : Integrable (fun x ↦ h x * f x) ν) (hpos : 0 < ∫ x, |h x * f x| ∂ν)
    (hnn : ∀ x, 0 ≤ h x * f x) :
    Var[fun x ↦ f x / optimalDensity ν f h x * h x;
      ν.withDensity fun x ↦ ENNReal.ofReal (optimalDensity ν f h x)] = 0 := by
  obtain ⟨⟨hg, hgm, hgi, hg1, hsupp, hint2⟩, -⟩ :=
    isMinOn_variance_optimalDensity hfm hhm hint hpos
  rw [variance_importanceSampling hgm hg hgi hg1 hsupp
    ((memLp_two_ratio_iff hfm hgm hhm hg).2 hint2)]
  set c := ∫ x, |h x * f x| ∂ν with hcdef
  have hc0 : c ≠ 0 := hpos.ne'
  have key : ∀ x, (h x * f x) ^ 2 / optimalDensity ν f h x = c * (h x * f x) := by
    intro x
    rw [optimalDensity, ← hcdef, abs_of_nonneg (hnn x)]
    by_cases h0 : h x * f x = 0
    · simp [h0]
    · field_simp
  have hc : ∫ x, h x * f x ∂ν = c :=
    integral_congr_ae (Eventually.of_forall fun x ↦ (abs_of_nonneg (hnn x)).symm)
  simp_rw [key, integral_const_mul, hc]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Use (Monte Carlo integration of a signed function): to estimate `∫ f dν` for an integrable `f`
of any sign, sample from a probability density `g` positive wherever `f ≠ 0` and average
`f(Xᵢ) / g(Xᵢ)`; this is the estimator with `h = 1`. -/
example {f g : α → ℝ} (hfm : Measurable f) (hgm : Measurable g) (hg : 0 ≤ g)
    (hsupp : ∀ᵐ x ∂ν, g x = 0 → f x = 0) (hfi : Integrable f ν) {X : ℕ → Ω → α}
    (hlaw : ∀ i, HasLaw (X i) (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) P)
    (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, f (X i ω) / g (X i ω)) / n) atTop
      (𝓝 (∫ x, f x ∂ν)) := by
  have := tendsto_importanceSampling (h := fun _ ↦ 1) hfm hgm measurable_const hg
    (by simpa using hsupp) (by simpa using hfi) hlaw hindep
  simpa using this

/-- Boundary: the instrumental density must be positive where the integrand is not zero, contrary
to the course's "no restriction on the choice of `g`". For `f = 1_[0,1]`, `g = 1_[2,3]` and
`h = 1`, the limit `E_g[(f / g) h]` of the estimator is `0`, while `E_f[h] = 1`. The left side only
involves `f / g` where `g > 0`, so the failure does not come from the convention `x / 0 = 0`. -/
example : ¬ ∀ f g : ℝ → ℝ, Measurable f → Measurable g → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
    ∫ x, f x = 1 → ∫ x, g x = 1 →
      ∫ x, f x / g x * 1 ∂(volume.withDensity fun x ↦ ENNReal.ofReal (g x)) = ∫ x, 1 * f x := by
  intro H
  set f := (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  set g := (Icc (2 : ℝ) 3).indicator (fun _ ↦ (1 : ℝ))
  have hfm : Measurable f := measurable_const.indicator measurableSet_Icc
  have hgm : Measurable g := measurable_const.indicator measurableSet_Icc
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf1 : ∫ x, f x = 1 := by simp [f, integral_indicator measurableSet_Icc]
  have hg1 : ∫ x, g x = 1 := by
    simp [g, integral_indicator measurableSet_Icc]; norm_num
  -- under `g` the integrand is `g (f / g) = 0`: `f = 0` where `g > 0`
  have hzero : ∀ x, g x * (f x / g x * 1) = 0 := by
    intro x
    by_cases hx : x ∈ Icc (2 : ℝ) 3
    · have : x ∉ Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.2, hx.1]
      simp [f, this]
    · simp [g, hx]
  have := H f g hfm hgm (fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x) hg0 hf1 hg1
  rw [integral_withDensity_eq_integral_toReal_smul hgm.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at this
  simp_rw [ENNReal.toReal_ofReal (hg0 _), smul_eq_mul] at this
  simp_rw [hzero, integral_zero, one_mul, hf1] at this
  exact zero_ne_one this

end MathlibExtTest.Probability.ImportanceSampling
