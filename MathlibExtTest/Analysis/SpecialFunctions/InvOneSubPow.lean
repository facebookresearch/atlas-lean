/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.InvOneSubPow
import Mathlib.Tactic.NormNum

/-! # Tests for the function `u ↦ (1 - u)⁻ⁿ`

At `u = 1/2` and `n = 3`, `(1 - u)⁻ⁿ = 8` lies above `1 + n u = 5/2`; at `u = -1` and `n = 2`,
`(1 - u)⁻ⁿ = 1/4` lies above `1 + n u = -1`. The function `(1 - u)⁻²` takes the values `4` and `16`
at `1/2` and `3/4`; `(1 - u)⁻¹` takes `4/3` at `1/4`, below the chord value `3/2` of its values at
`0` and `1/2`. -/

namespace MathlibExtTest.Analysis.SpecialFunctions.InvOneSubPow

open Filter Topology Set Asymptotics

/-- The tangent-line bound at `u = 1/2`, `n = 3`: `5/2 ≤ 8`. -/
example : 1 + (3 : ℕ) * (1 / 2 : ℝ) ≤ ((1 - 1 / 2 : ℝ) ^ 3)⁻¹ :=
  one_add_mul_le_inv_one_sub_pow 3 (by norm_num)

/-- The tangent-line bound at a negative point, `u = -1`, `n = 2`: `-1 ≤ 1/4`. -/
example : 1 + (2 : ℕ) * (-1 : ℝ) ≤ ((1 - (-1) : ℝ) ^ 2)⁻¹ :=
  one_add_mul_le_inv_one_sub_pow 2 (by norm_num)

/-- The second-order error for `n = 2`. -/
example : (fun u : ℝ => ((1 - u) ^ 2)⁻¹ - 1 - (2 : ℕ) * u) =O[𝓝 0] fun u => u ^ 2 :=
  isBigO_inv_one_sub_pow_sub_one_sub_mul 2

/-- Strict increase for `n = 2`: `(1 - 1/2)⁻² = 4 < 16 = (1 - 3/4)⁻²`. -/
example : ((1 - 1 / 2 : ℝ) ^ 2)⁻¹ < ((1 - 3 / 4 : ℝ) ^ 2)⁻¹ :=
  strictMonoOn_inv_one_sub_pow (n := 2) (by norm_num) (show (1 / 2 : ℝ) ∈ Iio 1 by norm_num)
    (show (3 / 4 : ℝ) ∈ Iio 1 by norm_num) (by norm_num)

/-- For `n = 0` the function is the constant `1`, so it is monotone but not strictly increasing. -/
example : MonotoneOn (fun u : ℝ => ((1 - u) ^ 0)⁻¹) (Iio 1) ∧
    ¬ StrictMonoOn (fun u : ℝ => ((1 - u) ^ 0)⁻¹) (Iio 1) := by
  refine ⟨monotoneOn_inv_one_sub_pow 0, fun h => ?_⟩
  have := h (show (0 : ℝ) ∈ Iio 1 by norm_num) (show (1 / 2 : ℝ) ∈ Iio 1 by norm_num)
    (by norm_num)
  norm_num at this

/-- Convexity for `n = 1` at the midpoint of `0` and `1/2`: `4/3 ≤ 3/2`. -/
example : ((1 - ((1 / 2 : ℝ) • 0 + (1 / 2 : ℝ) • (1 / 2))) ^ 1)⁻¹ ≤
    (1 / 2 : ℝ) • ((1 - 0 : ℝ) ^ 1)⁻¹ + (1 / 2 : ℝ) • ((1 - 1 / 2 : ℝ) ^ 1)⁻¹ :=
  (convexOn_inv_one_sub_pow 1).2 (show (0 : ℝ) ∈ Iio 1 by norm_num)
    (show (1 / 2 : ℝ) ∈ Iio 1 by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `(1 - u)⁻¹ → +∞` as `u → 1⁻`. -/
example : Tendsto (fun u : ℝ => ((1 - u) ^ 1)⁻¹) (𝓝[<] 1) atTop :=
  tendsto_inv_one_sub_pow_nhdsLT_one one_ne_zero

end MathlibExtTest.Analysis.SpecialFunctions.InvOneSubPow
