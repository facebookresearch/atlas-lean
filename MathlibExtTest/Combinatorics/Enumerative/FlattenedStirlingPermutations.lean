/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FlattenedStirlingPermutations
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt

-- The empty word contributes nothing to the one-run count.
example : flattenedStirlingRunCount 0 1 = 0 := by
  have hempty (w : Fin (2 * 0) → ℕ) : wordRunCount w = 0 := by
    simp [wordRunCount]
  simp [flattenedStirlingRunCount, hempty]

-- Equal adjacent letters stay in the same run.
example : IsStirlingPermutation 2 ![1, 1, 2, 2] ∧ IsFlattenedWord ![1, 1, 2, 2] ∧
    wordRunCount ![1, 1, 2, 2] = 1 := by
  unfold IsStirlingPermutation
  decide

-- A descent starts another run, even when its leading letter equals the first.
example : IsStirlingPermutation 2 ![1, 2, 2, 1] ∧ IsFlattenedWord ![1, 2, 2, 1] ∧
    wordRunCount ![1, 2, 2, 1] = 2 := by
  unfold IsStirlingPermutation
  decide


-- The starts are at positions 0, 3, 6, and 9. In particular the second group
-- contributes two runs, although its first element does not start a run.
private def fiveRunWitness : Fin (2 * 5) → ℕ := ![1, 2, 2, 1, 4, 4, 3, 5, 5, 3]

private theorem fiveRunWitness_stirling : IsStirlingPermutation 5 fiveRunWitness := by
  decide +kernel

private theorem fiveRunWitness_flat : IsFlattenedWord fiveRunWitness := by
  decide +kernel

example : wordRunCount fiveRunWitness = 4 := by decide +kernel

example : wordRunCount fiveRunWitness ≤ 4 := by
  have h := (isGreatest_flattenedStirling_runCount (n := 5) (hn := by decide)).2
    (show wordRunCount fiveRunWitness ∈ {r : ℕ | ∃ w : Fin (2 * 5) → ℕ,
      IsStirlingPermutation 5 w ∧ IsFlattenedWord w ∧ wordRunCount w = r} from
      ⟨fiveRunWitness, fiveRunWitness_stirling, fiveRunWitness_flat, rfl⟩)
  have hc : ⌈(2 * ((5 : ℕ) : ℚ)) / 3⌉₊ = 4 := (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  simpa only [hc] using h

example : ∃ w : Fin (2 * 6) → ℕ,
    IsStirlingPermutation 6 w ∧ IsFlattenedWord w ∧ wordRunCount w = 4 := by
  have hc : ⌈(2 * ((6 : ℕ) : ℚ)) / 3⌉₊ = 4 := (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
  simpa only [hc, Set.mem_ofPred_eq] using (isGreatest_flattenedStirling_runCount 6 (by decide)).1

end MetaMathlibExt
