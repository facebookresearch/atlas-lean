/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
public import Mathlib.Topology.Algebra.ConstMulAction
public import MathlibExt.Analysis.Convex.EllPosition.Lewis
public import MathlibExt.NumberTheory.ReverseMinkowski.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `ℓ`-norm against `exp (-π ‖x‖²) dx` and against the standard Gaussian

The measure `exp (-π ‖x‖²) dx` is the image of the standard Gaussian measure `γ` under
`z ↦ z / √(2π)`. Consequently `ellNorm L B = (∫ gauge L (B z)² dγ(z))^{1/2} / √(2π)`.
-/

@[expose] public section

namespace MathlibExt.ConvexBody

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex
open MathlibExt.GeometryOfNumbers (ellNorm)
open scoped RealInnerProductSpace NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian weight `x ↦ exp (-π ‖x‖²)` is integrable. -/
theorem integrable_exp_neg_pi_norm_sq :
    Integrable (fun x : E ↦ Real.exp (-Real.pi * ‖x‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (Real.pi : ℂ))
    (by simpa using Real.pi_pos) 0 0).norm
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1
  norm_cast

/-- `exp (-π ‖x‖²) dx` is the image of the standard Gaussian measure under `z ↦ z / √(2π)`:
`∫ f x exp (-π ‖x‖²) dx = ∫ f (z / √(2π)) dγ(z)` for every `f`. -/
theorem integral_mul_exp_neg_pi_eq (f : E → ℝ) :
    ∫ x, f x * Real.exp (-Real.pi * ‖x‖ ^ 2) =
      ∫ z, f ((√(2 * Real.pi))⁻¹ • z) ∂(stdGaussian E) := by
  set c : ℝ := (√(2 * Real.pi))⁻¹ with hcdef
  have hc : 0 < c := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hc2 : c ^ 2 = 1 / (2 * Real.pi) := by
    rw [hcdef, inv_pow, Real.sq_sqrt (by positivity), one_div]
  let g : E → ℝ≥0 := fun x ↦ (Real.exp (-Real.pi * ‖x‖ ^ 2)).toNNReal
  have hg : Measurable g := (by fun_prop : Continuous fun x : E ↦
    Real.exp (-Real.pi * ‖x‖ ^ 2)).measurable.real_toNNReal
  let ν : Measure E := volume.withDensity fun x ↦ (g x : ℝ≥0∞)
  have hfin : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity_ofReal integrable_exp_neg_pi_norm_sq.2
  have hmeas : Measurable fun z : E ↦ c • z := by fun_prop
  have hfin' : IsProbabilityMeasure ((stdGaussian E).map fun z ↦ c • z) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  have hν : ν = (stdGaussian E).map fun z ↦ c • z := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_map_smul, charFun_stdGaussian, charFun_apply,
      integral_withDensity_eq_integral_smul hg]
    have h1 : ∀ x : E, g x • cexp (⟪x, t⟫ * I) =
        cexp (-(Real.pi : ℂ) * ‖x‖ ^ 2 + I * ⟪t, x⟫) := by
      intro x
      rw [NNReal.smul_def, Complex.real_smul, Real.coe_toNNReal _ (Real.exp_pos _).le,
        Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm]
      push_cast
      ring_nf
    simp_rw [h1]
    rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by simpa using Real.pi_pos),
      div_self (by exact_mod_cast Real.pi_pos.ne'), Complex.one_cpow, one_mul]
    congr 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    push_cast
    rw [mul_pow, show ((c : ℂ)) ^ 2 = 1 / (2 * (Real.pi : ℂ)) by exact_mod_cast hc2,
      Complex.I_sq]
    field_simp
    ring
  have hL : ∫ x, f x * Real.exp (-Real.pi * ‖x‖ ^ 2) = ∫ x, f x ∂ν := by
    rw [integral_withDensity_eq_integral_smul hg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change f x * Real.exp (-Real.pi * ‖x‖ ^ 2) =
      ((Real.exp (-Real.pi * ‖x‖ ^ 2)).toNNReal : ℝ) * f x
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
  rw [hL, hν]
  have hmp : MeasurePreserving (fun z : E ↦ c • z) (stdGaussian E)
      ((stdGaussian E).map fun z ↦ c • z) := ⟨hmeas, rfl⟩
  exact (hmp.integral_comp (Homeomorph.smulOfNeZero c hc.ne').measurableEmbedding f).symm

/-- `ellNorm L B = (∫ gauge L (B z)² dγ(z))^{1/2} / √(2π)`. -/
theorem ellNorm_eq (L : Set E) (B : E →L[ℝ] E) :
    ellNorm L B = (√(2 * Real.pi))⁻¹ * √(∫ z, gauge L (B z) ^ 2 ∂(stdGaussian E)) := by
  have hc : 0 ≤ (√(2 * Real.pi))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  unfold ellNorm
  rw [integral_mul_exp_neg_pi_eq (fun x ↦ gauge L (B x) ^ 2)]
  have h : ∀ z, gauge L (B ((√(2 * Real.pi))⁻¹ • z)) ^ 2 =
      ((√(2 * Real.pi))⁻¹) ^ 2 * gauge L (B z) ^ 2 := fun z ↦ by
    rw [map_smul, gauge_smul_of_nonneg hc, smul_eq_mul, mul_pow]
  simp_rw [h, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

end MathlibExt.ConvexBody
