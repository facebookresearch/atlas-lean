/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedBehrendSequenceErdosProblem26Wanted

namespace MathlibExt.NumberTheory.ShiftedBehrendSequenceErdosProblem26Wanted

/-- The statement is proved and available under its name. -/
example : ¬ existsShiftWithDensityOneMultiples := existsShiftWithDensityOneMultiples_refuted

/-- The counterexample set is infinite, does not contain `0`, and contains `16 = 2 ^ (2 + 2)`. -/
example : sparsePowersOfTwo.Infinite ∧ 0 ∉ sparsePowersOfTwo ∧ 16 ∈ sparsePowersOfTwo :=
  ⟨sparsePowersOfTwo_infinite, zero_notMem_sparsePowersOfTwo, ⟨2, by norm_num⟩⟩

/-- For the shift `k = 1` and `N = 100`, at most `50` of `1, …, 100` have a divisor
`2 ^ (i + 2) + 1`. -/
example : ((shiftedMultiples sparsePowersOfTwo 1 ∩ Set.Icc 1 100).ncard : ℝ) ≤ (100 : ℕ) / 2 :=
  ncard_shiftedMultiples_le 1 100

end MathlibExt.NumberTheory.ShiftedBehrendSequenceErdosProblem26Wanted
