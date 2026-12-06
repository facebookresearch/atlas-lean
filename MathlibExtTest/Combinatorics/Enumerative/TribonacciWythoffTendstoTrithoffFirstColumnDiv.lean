/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TribonacciWythoffTendstoTrithoffFirstColumnDiv

/-!
# Tests for growth of the first Trithoff column

The growth theorem gives convergence to the equivalent value `(α ^ 2 + 1) / 2`
for every real root of `α ^ 3 = α ^ 2 + α + 1`.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Proposition 6 (`jis-2025-25.5.4-prop-6`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.TribonacciWythoffTendstoTrithoffFirstColumnDiv

open MetaMathlibExt

example (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1) :
    Filter.Tendsto
      (fun r : ℕ => (Nat.nth (fun n => 0 < n ∧ ∃ w, IsTribonacciRepr w n ∧ w.getD 0 0 = 1) r
        : ℝ) / (r + 1))
      Filter.atTop (nhds ((α ^ 2 + 1) / 2)) := by
  have hne : α - 1 ≠ 0 := by
    intro h
    have h1 : α = 1 := by linarith
    norm_num [h1] at hα
  have heq : α / (α - 1) = (α ^ 2 + 1) / 2 := by
    field_simp
    nlinarith [hα]
  simpa only [heq] using tendsto_trithoff_first_column_div α hα

end MathlibExtTest.Combinatorics.Enumerative.TribonacciWythoffTendstoTrithoffFirstColumnDiv
