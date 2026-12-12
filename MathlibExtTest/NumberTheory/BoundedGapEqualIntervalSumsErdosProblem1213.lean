/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedGapEqualIntervalSumsErdosProblem1213

/-!
# Tests for equal interval sums in bounded-gap sequences

`MathlibExt.NumberTheory.BoundedGapEqualIntervalSumsErdosProblem1213Wanted.boundedGapEqualIntervalSums_holds` (https://www.erdosproblems.com/1213)
is applied to every tail of a sequence with gaps alternating between three and one, and
to a sequence whose extension beyond the tested prefix is zero.
-/

namespace MathlibExtTest.NumberTheory.BoundedGapEqualIntervalSumsErdosProblem1213

open MathlibExt.NumberTheory.BoundedGapEqualIntervalSumsErdosProblem1213Wanted

example (N : ℕ) :
    ∃ s, HasEqualIntervalSums (fun t => 7 + 2 * (N + t) + (N + t) % 2) s := by
  obtain ⟨f, hf⟩ := boundedGapEqualIntervalSums_holds (7 + 2 * N + N % 2) 3
    (by omega) (by decide)
  refine ⟨f + 2, hf (f + 2) _ (by omega) ?_ ?_ ?_⟩
  · simp
  · intro t _
    omega
  · omega

example :
    ∃ s, HasEqualIntervalSums (fun t => if t < s then 7 + 2 * t + t % 2 else 0) s := by
  obtain ⟨f, hf⟩ := boundedGapEqualIntervalSums_holds 7 3 (by decide) (by decide)
  let s := f + 2
  refine ⟨s, hf s _ (by dsimp [s]; omega) ?_ ?_ ?_⟩
  · simp [s]
  · intro t ht
    have ht' : t < s := by omega
    simp only [ite_eq_left ht, ite_eq_left ht']
    omega
  · have hs : s - 1 < s := by dsimp [s]; omega
    simp only [ite_eq_left hs]
    dsimp [s]
    omega

end MathlibExtTest.NumberTheory.BoundedGapEqualIntervalSumsErdosProblem1213
