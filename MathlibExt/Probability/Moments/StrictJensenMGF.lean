/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Strict Jensen inequality for the moment-generating function

Let `X` be an integrable real random variable on a probability space that is not almost surely
constant, and let `t ≠ 0`. Since `exp` is strictly convex, the expectation of `exp (t X)` is
strictly larger than the exponential of `t` times the mean of `X`.

## Main results

* `ProbabilityTheory.exp_mul_integral_lt_mgf`: `exp (t E[X]) < mgf X μ t` when `exp (t X)` is
  integrable.
* `ProbabilityTheory.ofReal_exp_mul_integral_lt_lintegral`: the same inequality with the
  expectation of the positive random variable `exp (t X)` taken in `[0, ∞]`, as a lower Lebesgue
  integral, with no integrability assumption on `exp (t X)`.
-/

@[expose] public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {t : ℝ}

/-- **Strict Jensen inequality for the moment-generating function.** Let `μ` be a probability
measure and `X` an integrable real random variable that is not `μ`-almost everywhere equal to a
constant. If `t ≠ 0` and `exp (t X)` is integrable, then `exp (t E[X]) < mgf X μ t`.

Source: derived here from Mathlib's strict Jensen inequality
`StrictConvexOn.ae_eq_const_or_map_average_lt`, applied to the strictly convex function `exp`
and the random variable `t X`. -/
theorem exp_mul_integral_lt_mgf [IsProbabilityMeasure μ] (ht : t ≠ 0) (hX : Integrable X μ)
    (hexp : Integrable (fun ω => exp (t * X ω)) μ) (hnc : ¬∃ c, X =ᵐ[μ] fun _ => c) :
    exp (t * ∫ ω, X ω ∂μ) < mgf X μ t := by
  rcases strictConvexOn_exp.ae_eq_const_or_map_average_lt continuousOn_exp isClosed_univ
      (f := fun ω => t * X ω) (Filter.Eventually.of_forall fun _ => mem_univ _)
      (hX.const_mul t) hexp with hconst | hlt
  · refine absurd ⟨(⨍ ω, t * X ω ∂μ) / t, ?_⟩ hnc
    filter_upwards [hconst] with ω hω
    simp only [Function.const_apply] at hω
    rw [← hω, mul_div_cancel_left₀ _ ht]
  · simpa only [average_eq_integral, integral_const_mul, Function.comp_apply, mgf] using hlt

/-- **Strict Jensen inequality for the expectation of `exp (t X)` in `[0, ∞]`.** Let `μ` be a
probability measure and `X` an integrable real random variable that is not `μ`-almost everywhere
equal to a constant. If `t ≠ 0`, then
`ENNReal.ofReal (exp (t E[X])) < ∫⁻ ω, ENNReal.ofReal (exp (t X ω)) ∂μ`; the right side is `∞`
when `exp (t X)` is not integrable.

Source: derived here from `ProbabilityTheory.exp_mul_integral_lt_mgf`. -/
theorem ofReal_exp_mul_integral_lt_lintegral [IsProbabilityMeasure μ] (ht : t ≠ 0)
    (hX : Integrable X μ) (hnc : ¬∃ c, X =ᵐ[μ] fun _ => c) :
    ENNReal.ofReal (exp (t * ∫ ω, X ω ∂μ)) < ∫⁻ ω, ENNReal.ofReal (exp (t * X ω)) ∂μ := by
  have hpos : 0 ≤ᵐ[μ] fun ω => exp (t * X ω) :=
    Filter.Eventually.of_forall fun _ => (exp_pos _).le
  by_cases hexp : Integrable (fun ω => exp (t * X ω)) μ
  · rw [← ofReal_integral_eq_lintegral_ofReal hexp hpos]
    exact (ENNReal.ofReal_lt_ofReal_iff (mgf_pos hexp)).2 (exp_mul_integral_lt_mgf ht hX hexp hnc)
  · have htop : ∫⁻ ω, ENNReal.ofReal (exp (t * X ω)) ∂μ = ⊤ := by
      by_contra hne
      exact hexp ⟨(hX.aemeasurable.const_mul t).exp.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal hpos).2 (lt_top_iff_ne_top.2 hne)⟩
    rw [htop]
    exact ENNReal.ofReal_lt_top

end ProbabilityTheory
