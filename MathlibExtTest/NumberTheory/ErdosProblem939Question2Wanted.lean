/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.ErdosProblem939Question2Wanted

namespace MathlibExt.NumberTheory.ErdosProblem939Question2Wanted

/-- The statement is proved and available under its name. -/
example : ¬ conjecture := conjecture_refuted

/-- `summands 3 1` is `{64, 2916, 1080, 36}`: `(3 - 1) ^ 6`, `12 * 3 ^ 5`, `40 * 3 ^ 3` and
`12 * 3`. -/
example : summands 3 1 = {64, 2916, 1080, 36} := by decide

/-- The four numbers of `summands 3 1` add up to `(3 + 1) ^ 6 = 4096`. -/
example : ∑ s ∈ summands 3 1, s = 4 ^ 6 := by decide

/-- The first member of the infinite family, `q = 121 = 30 * 4 + 1`. -/
example : summands (121 ^ 6) (30 ^ 6) ∈ Erdos939Sums 6 :=
  summands_mem_erdos939Sums (q := 121) (by norm_num) (by decide)

/-- `Erdos939Sums 6` is infinite. -/
example : (Erdos939Sums 6).Infinite := erdos939Sums_six_infinite

end MathlibExt.NumberTheory.ErdosProblem939Question2Wanted
