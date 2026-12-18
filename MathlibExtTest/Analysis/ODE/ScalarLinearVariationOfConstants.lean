/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ScalarLinearVariationOfConstants
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-!
# Tests for variation of constants with integrable coefficients

* With `r ≡ 0` and `g ≡ 1` the formula is `x₀ + t`.
* The coefficient `r = 1` on `[0, ∞)` and `-1` on `(-∞, 0)` is bounded and measurable but not
  continuous; the formula still solves the integral equation.
* With `r ≡ 1` and `g ≡ 0`, the continuous solution `eᵗ` of `x = 1 + ∫₀ᵗ x` is the formula.
* The coefficient `1` on `(-∞, 1]` and `0` beyond is continuous on `[0, 1]` but not at `1`; the
  formula still has the one-sided derivative `r x + g` within `[0, 1]` at `1`.
* With a constant forcing `h ≡ L`, `∫_0^t e^{-δ (t - s)} L ds → L / δ`, and the integrals of a
  constant over unit intervals are that constant.
* For `χ(t) = -t`, which tends to `-∞`, late record lows exist.
-/

open MeasureTheory Filter Topology
open MathlibExt.Analysis.ODE

namespace MathlibExtTest.Analysis.ODE.ScalarLinearVariationOfConstants

/-- With `r ≡ 0` and `g ≡ 1` the formula is `x₀ + t`. -/
example (x₀ t : ℝ) : scalarVariationOfConstants (fun _ => 0) (fun _ => 1) x₀ t = x₀ + t := by
  simp [scalarVariationOfConstants]

-- The coefficient `1` on `[0, ∞)` and `-1` on `(-∞, 0)`.
private noncomputable def stepRate : ℝ → ℝ := fun s => if 0 ≤ s then 1 else -1

private theorem stepRate_locallyIntegrable : LocallyIntegrable stepRate volume := by
  have hmeas : Measurable stepRate :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  refine locallyIntegrable_iff.2 fun K hK => Measure.integrableOn_of_bounded
    hK.measure_lt_top.ne hmeas.aestronglyMeasurable (M := 1) (ae_of_all _ fun s => ?_)
  simp only [stepRate]
  split_ifs <;> norm_num

/-- With the discontinuous coefficient `stepRate` and `g ≡ 1`, the formula solves the integral
equation from `x(0) = 2`. -/
example (t : ℝ) :
    scalarVariationOfConstants stepRate (fun _ => 1) 2 t =
      2 + ∫ s in (0 : ℝ)..t, (stepRate s * scalarVariationOfConstants stepRate (fun _ => 1) 2 s
        + 1) :=
  scalarVariationOfConstants_integral_eq stepRate_locallyIntegrable continuous_const 2 t

/-- `eᵗ` is the solution of `x = 1 + ∫₀ᵗ x`, so it is the formula with `r ≡ 1` and `g ≡ 0`. -/
example (t : ℝ) : Real.exp t = scalarVariationOfConstants (fun _ => 1) (fun _ => 0) 1 t := by
  have h := eq_scalarVariationOfConstants (r := fun _ => (1 : ℝ)) (g := fun _ => 0)
    (locallyIntegrable_const 1) continuous_const Real.continuous_exp (fun t => ?_) t
  · simpa using h
  · simp only [one_mul, add_zero]
    rw [integral_exp, Real.exp_zero]
    ring

-- The coefficient `1` on `(-∞, 1]` and `0` beyond: continuous on `[0, 1]`, not at `1`.
private noncomputable def cutRate : ℝ → ℝ := fun s => if s ≤ 1 then 1 else 0

/-- With `r = cutRate`, `g ≡ 0` and `x₀ = 1`, the formula has the one-sided derivative
`r(1) x(1) = x(1)` within `[0, 1]` at the endpoint `1`, although `cutRate` is not continuous at
`1`: only its continuity on `[0, 1]` is used. -/
example : HasDerivWithinAt (scalarVariationOfConstants cutRate (fun _ => 0) 1)
    (scalarVariationOfConstants cutRate (fun _ => 0) 1 1) (Set.Icc 0 1) 1 := by
  have hr : ContinuousOn cutRate (Set.Icc 0 1) :=
    (continuousOn_const (c := (1 : ℝ))).congr fun s hs => by simp [cutRate, hs.2]
  refine (hasDerivWithinAt_scalarVariationOfConstants ⟨le_rfl, zero_le_one⟩ hr
    continuousOn_const 1 ⟨zero_le_one, le_rfl⟩).congr_deriv ?_
  simp [cutRate]

/-- With the constant forcing `L` and `δ = 2`, `∫_0^t e^{-2 (t - s)} L ds → L / 2`. -/
example (L : ℝ) : Tendsto (fun t => ∫ s in (0 : ℝ)..t, Real.exp (-(2 * (t - s))) * L) atTop
    (𝓝 (L / 2)) :=
  tendsto_integral_exp_neg_mul_sub_mul two_pos continuous_const tendsto_const_nhds 0

/-- The integrals of the constant `3` over the unit intervals `[n, n + 1]` tend to `3`. -/
example : Tendsto (fun n : ℕ => ∫ _ in (n : ℝ)..(n + 1), (3 : ℝ)) atTop (𝓝 3) :=
  tendsto_intervalIntegral_nat_add_one_of_tendsto continuous_const tendsto_const_nhds

/-- A function tending to `-∞` has late record lows: for `χ(t) = -t` every `t ≥ 0` is one. -/
example (K : ℝ) : ∃ t, K ≤ t ∧ 0 ≤ t ∧ ∀ s ∈ Set.Icc 0 t, -t ≤ -s :=
  exists_ge_forall_le_of_tendsto_atBot continuous_neg tendsto_neg_atTop_atBot K

end MathlibExtTest.Analysis.ODE.ScalarLinearVariationOfConstants
