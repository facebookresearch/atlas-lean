/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Moment-generating function of a uniform law on a real interval

For `a < b` and `t ≠ 0`, a real random variable uniform on `[a, b]` has moment-generating
function `(exp (t * b) - exp (t * a)) / (t * (b - a))` at `t`; on `[-1, 1]` this is `sinh t / t`.

## Main results

* `MeasureTheory.pdf.IsUniform.mgf_of_Icc`: the moment-generating function on `[a, b]`.
* `MeasureTheory.pdf.IsUniform.mgf_of_Icc_neg_one_one`: its value `sinh t / t` on `[-1, 1]`.
-/

@[expose] public section

open Set ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.pdf.IsUniform

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {a b : ℝ}

/-- **Moment-generating function of a uniform law on an interval.** For `a < b` and `t ≠ 0`, a
real random variable `X` uniform on `[a, b]` has
`mgf X P t = (exp (t * b) - exp (t * a)) / (t * (b - a))`.

Source: derived here from the change of variables `ProbabilityTheory.HasLaw.integral_comp` and
the substitution `intervalIntegral.integral_comp_mul_left` in `integral_exp`. -/
theorem mgf_of_Icc (hab : a < b) (hu : IsUniform X (Icc a b) P) {t : ℝ} (ht : t ≠ 0) :
    mgf X P t = (Real.exp (t * b) - Real.exp (t * a)) / (t * (b - a)) := by
  calc
    mgf X P t = ∫ x, Real.exp (t * x) ∂ProbabilityTheory.cond volume (Icc a b) :=
      HasLaw.integral_comp (f := fun x : ℝ ↦ Real.exp (t * x)) hu (by fun_prop)
    _ = (b - a)⁻¹ * (t⁻¹ * (Real.exp (t * b) - Real.exp (t * a))) := by
      rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, Real.volume_Icc,
        ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) ht, integral_exp,
        smul_eq_mul]
    _ = (Real.exp (t * b) - Real.exp (t * a)) / (t * (b - a)) := by
      field_simp [(sub_pos.mpr hab).ne']

/-- **Moment-generating function of the uniform law on `[-1, 1]`.** For `t ≠ 0`, a real random
variable `X` uniform on `[-1, 1]` has `mgf X P t = sinh t / t`.

Source: derived here from `MeasureTheory.pdf.IsUniform.mgf_of_Icc` and `Real.sinh_eq`. -/
theorem mgf_of_Icc_neg_one_one (hu : IsUniform X (Icc (-1) 1) P) {t : ℝ} (ht : t ≠ 0) :
    mgf X P t = Real.sinh t / t := by
  rw [mgf_of_Icc (by norm_num) hu ht, Real.sinh_eq]
  field_simp
  ring_nf

end MeasureTheory.pdf.IsUniform
