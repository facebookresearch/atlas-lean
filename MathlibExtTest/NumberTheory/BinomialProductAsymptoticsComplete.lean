/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomialProductAsymptoticsComplete

set_option autoImplicit false

namespace MathlibExtTest.NumberTheory.BinomialProductAsymptoticsComplete

open Filter MetaMathlibExt Topology

-- Positive checks at concrete parameters.

example : factorialProductConstant 2 < factorialProductConstant 1 :=
  factorialProductConstant_strictAnti_tendsto_one.1 (by omega : 0 < 1)

example : factorialProductConstant 3 < factorialProductConstant 2 :=
  factorialProductConstant_strictAnti_tendsto_one.1 (by omega : 1 < 2)

example :
    factorialProductConstant 3 / (factorialProductConstant 1 * factorialProductConstant 2) ∈
      Set.Ico (factorialProductConstant 2 / factorialProductConstant 1 ^ 2) 1 :=
  factorialProductConstant_ratio_mem_Ico 3 1 (by omega) (by omega)

example :
    Tendsto (fun m : ℕ => (∏ n ∈ Finset.Icc 1 m, ((2 * n).choose n : ℝ)) /
        binomialProductComparison 2 1 m)
      atTop (𝓝 (factorialProductConstant 2 /
        (factorialProductConstant 1 * factorialProductConstant 1) *
          (2 * Real.pi) ^ (-(1 : ℝ) / 4))) := by
  simpa using (tendsto_prod_choose_div 2 1 (by omega) (by omega)).1

example :
    Tendsto (fun a : ℕ => (a : ℝ) ^ (-((1 : ℝ) * (1 + 1) / 2)) *
        ∏ ν ∈ Finset.Icc 1 1, ((a * ν).choose ν : ℝ))
      atTop (𝓝 (∏ ν ∈ Finset.Icc 1 1, ((1 : ℕ).choose ν : ℝ))) := by
  simpa using (tendsto_binomialProduct_limit_row 1 (by omega) 1 (by norm_num)).2.1

-- Negative check: the strict upper bound `< 1` in `factorialProductConstant_ratio_mem_Ico` fails
-- when `b = a` (for `a = 1, b = 1`, `F_1 / (F_1 * F_0) = 1` since `F_0 = 1`).
example : ¬ factorialProductConstant 1 /
    (factorialProductConstant 1 * factorialProductConstant (1 - 1)) < 1 := by
  have h0 : factorialProductConstant 0 = 1 := by
    simp [factorialProductConstant]
  have h1 : factorialProductConstant 1 ≠ 0 := (factorialProductConstant_pos 1).ne'
  simp [h0, div_self h1]

end MathlibExtTest.NumberTheory.BinomialProductAsymptoticsComplete
