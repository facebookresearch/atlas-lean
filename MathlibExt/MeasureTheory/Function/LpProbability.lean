/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Lebesgue spaces of a probability measure

For a probability measure `μ` and `1 ≤ q ≤ p`, the `L^q` norm is at most the `Lᵖ` norm. This gives
three bounded maps on `Lᵖ(μ)`: `∫ |f| dμ ≤ ‖f‖_p` (`integral_abs_le_norm`); integration against an
essentially bounded weight, as a bounded linear functional (`weightedIntegral`); and the inclusion
of `Lᵖ(μ)` into `L^q(μ)`, as a bounded linear map (`lpInclusion`).

## Main definitions

* `weightedIntegral`: `f ↦ ∫ φ f dμ` on `Lᵖ(μ)` for an essentially bounded weight `φ`.
* `lpInclusion`: the inclusion `Lᵖ(μ) → L^q(μ)` for `q ≤ p`.

## Main results

* `integral_abs_le_norm`: `∫ |f| dμ ≤ ‖f‖_p`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace MathlibExt.MeasureTheory.LpProbability

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {p : ℝ≥0∞}
  [hp : Fact (1 ≤ p)]

/-- **The integral of the absolute value is at most the `Lᵖ` norm.** For a probability measure
`μ` and `p ≥ 1`, every `f ∈ Lᵖ(μ)` has `∫ |f| dμ ≤ ‖f‖_p`.

Source: derived here, from the monotonicity of `Lᵖ` norms in `p` for a probability measure
(Mathlib's `eLpNorm_le_eLpNorm_of_exponent_le`). -/
theorem integral_abs_le_norm (f : Lp ℝ p μ) : ∫ x, |f x| ∂μ ≤ ‖f‖ := by
  have h1 : ∫ x, |f x| ∂μ = (eLpNorm f 1 μ).toReal := by
    have h := integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)
    simp only [Real.norm_eq_abs] at h
    rw [eLpNorm_one_eq_lintegral_eNorm, h]
    exact Lp.aestronglyMeasurable f
  rw [h1, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le hp.out)

omit [IsProbabilityMeasure μ] in
private theorem integrable_weight_mul [IsFiniteMeasure μ] {φ : α → ℝ}
    (hφ : AEStronglyMeasurable φ μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) (f : Lp ℝ p μ) :
    Integrable (fun x => φ x * f x) μ :=
  ((Lp.memLp f).integrable hp.out).bdd_mul hφ hC

/-- **Integration against an essentially bounded weight.** For a probability measure `μ`,
`p ≥ 1` and a weight `φ` with `|φ| ≤ C` almost everywhere, the bounded linear functional
`f ↦ ∫ φ f dμ` on `Lᵖ(μ)`.

Source: introduced here. -/
noncomputable def weightedIntegral (φ : α → ℝ) (hφ : AEStronglyMeasurable φ μ) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) : Lp ℝ p μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, φ x * f x ∂μ
      map_add' := fun f g => by
        rw [← integral_add (integrable_weight_mul hφ hC f) (integrable_weight_mul hφ hC g)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
        ring }
    C fun f => by
      have hC0 : 0 ≤ C := by
        obtain ⟨x, hx⟩ := hC.exists
        exact (norm_nonneg _).trans hx
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ x, |φ x * f x| ∂μ ≤ ∫ x, C * |f x| ∂μ := by
            refine integral_mono_ae (integrable_weight_mul hφ hC f).abs
              (((Lp.memLp f).integrable hp.out).abs.const_mul C) ?_
            filter_upwards [hC] with x hx
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hx)
              (abs_nonneg _)
        _ = C * ∫ x, |f x| ∂μ := integral_const_mul _ _
        _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_left (integral_abs_le_norm f) hC0

/-- **The value of an integral against a weight.** `weightedIntegral φ f = ∫ φ f dμ`.

Source: derived here. -/
theorem weightedIntegral_apply (φ : α → ℝ) (hφ : AEStronglyMeasurable φ μ) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) (f : Lp ℝ p μ) :
    weightedIntegral φ hφ hC f = ∫ x, φ x * f x ∂μ := rfl

/-- **Inclusion between Lebesgue spaces of a probability measure.** For a probability measure `μ`
and `1 ≤ q ≤ p`, the inclusion `Lᵖ(μ) → L^q(μ)`, a bounded linear map of norm at most `1`.

Source: introduced here. -/
noncomputable def lpInclusion {q : ℝ≥0∞} [Fact (1 ≤ q)] (hqp : q ≤ p) : Lp ℝ p μ →L[ℝ] Lp ℝ q μ :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).mono_exponent hqp).toLp f
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (Lp.coeFn_add f g)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_smul c f) }
    1 fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Lp.norm_def]
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hqp))]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le hqp)

/-- **The inclusion between Lebesgue spaces keeps the function.** `lpInclusion f = f` almost
everywhere.

Source: derived here. -/
theorem coeFn_lpInclusion {q : ℝ≥0∞} [Fact (1 ≤ q)] (hqp : q ≤ p) (f : Lp ℝ p μ) :
    lpInclusion hqp f =ᵐ[μ] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hqp)

end MathlibExt.MeasureTheory.LpProbability
