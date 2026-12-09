/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Basic
import MathlibExt.Probability.Distributions.Gamma

/-!
# Sums of independent gamma variables

If `X` has the gamma law `Γ(a, r)` (shape `a > 0`, rate `r > 0`), `Y` has the gamma law
`Γ(b, r)` with the same rate, and `X` and `Y` are independent, then `X + Y` has the gamma law
`Γ(a + b, r)`. In particular the sum of two independent exponential variables of rate `r`
(`expMeasure r = gammaMeasure 1 r`) has the gamma law of shape `2`.

The proof compares moment generating functions: by independence the moment generating function
of `X + Y` is the product `(r / (r - t)) ^ a (r / (r - t)) ^ b = (r / (r - t)) ^ (a + b)` for
`t < r`, and both sides vanish for `t ≥ r`, where the exponential moments are infinite; a
probability law with the moment generating function of `Γ(a + b, r)` is that law
(`eq_gammaMeasure_of_mgf_eq`).

## Main results

* `ProbabilityTheory.IndepFun.hasLaw_add_gammaMeasure`: `Γ(a, r) + Γ(b, r) = Γ(a + b, r)` for
  independent summands.

## References

* N. L. Johnson, S. Kotz and N. Balakrishnan, *Continuous Univariate Distributions*, vol. 1,
  2nd ed., Wiley (1994), ch. 17.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Sum of independent gamma variables with a common rate.** Let `a, b, r > 0`. If `X` has
the gamma law with shape `a` and rate `r`, `Y` has the gamma law with shape `b` and the same rate
`r`, and `X` and `Y` are independent, then `X + Y` has the gamma law with shape `a + b` and rate
`r`. -/
theorem IndepFun.hasLaw_add_gammaMeasure {X Y : Ω → ℝ} {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hX : HasLaw X (gammaMeasure a r) μ) (hY : HasLaw Y (gammaMeasure b r) μ)
    (hXY : IndepFun X Y μ) : HasLaw (X + Y) (gammaMeasure (a + b) r) μ := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have := hX.isProbabilityMeasure
  have hS : AEMeasurable (X + Y) μ := hX.aemeasurable.add hY.aemeasurable
  refine ⟨hS, eq_gammaMeasure_of_mgf_eq (add_pos ha hb) hr ?_⟩
  have hmgfX : mgf X μ = mgf id (gammaMeasure a r) := by
    rw [← mgf_id_map hX.aemeasurable, hX.map_eq]
  have hmgfY : mgf Y μ = mgf id (gammaMeasure b r) := by
    rw [← mgf_id_map hY.aemeasurable, hY.map_eq]
  funext t
  rw [mgf_id_map hS, hXY.mgf_add' hX.aemeasurable.aestronglyMeasurable
    hY.aemeasurable.aestronglyMeasurable, hmgfX, hmgfY]
  rcases lt_or_ge t r with ht | ht
  · rw [mgf_gammaMeasure_of_lt ha hr ht, mgf_gammaMeasure_of_lt hb hr ht,
      mgf_gammaMeasure_of_lt (add_pos ha hb) hr ht,
      Real.rpow_add (div_pos hr (sub_pos.2 ht))]
  · rw [mgf_undef (X := id) (not_integrable_exp_mul_gammaMeasure ha hr ht),
      mgf_undef (X := id) (not_integrable_exp_mul_gammaMeasure (add_pos ha hb) hr ht), zero_mul]

end ProbabilityTheory
