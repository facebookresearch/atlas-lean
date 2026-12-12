/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.Parameterized.PermutationConsensusCycleMedian

set_option autoImplicit false

namespace Cslib.Complexity.PermutationConsensus

open MetaMathlibExt.BitstringEncoding (bitEncode)

-- The identity against itself has `n + 1` cycles, one per reality edge.
example : realityDesireCycles [1, 2] [1, 2] = 3 := by decide

-- One block interchange apart: `n + 1 - c = 2`.
example : realityDesireCycles [2, 1] [1, 2] = 1 := by decide
example : realityDesireCycles [3, 1, 2] [1, 2, 3] = 2 := by decide

-- A pair with neither word the identity: the cycle count and the move search agree.
example : realityDesireCycles [3, 1, 4, 2] [2, 4, 1, 3] = 1 := by decide
example : within (.moves .blockInterchange) [3, 1, 4, 2] [2, 4, 1, 3] 1 = false := by decide
example : within (.moves .blockInterchange) [3, 1, 4, 2] [2, 4, 1, 3] 2 = true := by decide

-- Christie's formula agrees with the move search on a small pair, in both directions.
example : within (.moves .blockInterchange) [3, 1, 2] [1, 2, 3] 1 = true :=
  (within_blockInterchange_iff_realityDesireCycles (n := 3) (by decide) (by decide) 1).mpr
    (by decide)

example : within (.moves .blockInterchange) [3, 1, 2] [1, 2, 3] 0 = false := by
  rw [Bool.eq_false_iff, ne_eq,
    within_blockInterchange_iff_realityDesireCycles (n := 3) (by decide) (by decide) 0]
  decide

-- The reversal `[3, 2, 1]` is one block interchange, of the blocks `3` and `1` around `2`.
example : realityDesireCycles [3, 2, 1] [1, 2, 3] = 2 := by decide

-- `[2, 1, 4, 3]` has a single cycle, so it needs two block interchanges.
example : realityDesireCycles [2, 1, 4, 3] [1, 2, 3, 4] = 1 := by decide

example : within (.moves .blockInterchange) [2, 1, 4, 3] [1, 2, 3, 4] 1 = false := by
  rw [Bool.eq_false_iff, ne_eq,
    within_blockInterchange_iff_realityDesireCycles (n := 4) (by decide) (by decide) 1]
  decide

example : within (.moves .blockInterchange) [2, 1, 4, 3] [1, 2, 3, 4] 2 = true :=
  (within_blockInterchange_iff_realityDesireCycles (n := 4) (by decide) (by decide) 2).mpr
    (by decide)

-- Both agree with the move search itself.
example : within (.moves .blockInterchange) [2, 1, 4, 3] [1, 2, 3, 4] 1 = false := by decide
example : within (.moves .blockInterchange) [2, 1, 4, 3] [1, 2, 3, 4] 2 = true := by decide
example : within (.moves .blockInterchange) [3, 2, 1] [1, 2, 3] 1 = true := by decide

-- The median characterization on two rows: the center `[1, 2]` costs `0 + 2 = 2 ≤ 2 * 1`.
example : accepts (.moves .blockInterchange) .median none ([[1, 2], [2, 1]], 1) = true :=
  (accepts_blockInterchange_median_iff _ _).mpr ⟨by decide, [1, 2], by decide, by decide⟩

-- An ill-formed row list is rejected whatever the budget.
example : accepts (.moves .blockInterchange) .median none ([[1, 2], [1, 3]], 5) = false := by
  decide

-- The threshold map keeps the rows and turns `k = 7` into `(3 * 3 - 7) / 2 = 1`.
example : cycleMedianToBlockMedian (bitEncode (([[1, 2], [1, 2], [2, 1]], 7) : Instance)) =
    bitEncode (([[1, 2], [1, 2], [2, 1]], 1) : Instance) := by
  simp [cycleMedianToBlockMedian]

-- A word that does not decode is left unchanged, and both languages reject it.
example : cycleMedianToBlockMedian [true] = [true] := by decide
example : cycleMedianThreeLanguage [true] = false := by decide

-- Wrong arity: two rows are rejected, whatever the threshold.
example : cycleMedianThreeLanguage (bitEncode (([[1, 2], [2, 1]], 0) : Instance)) = false := by
  simp [cycleMedianThreeLanguage]

-- A threshold above `3 (n + 1)` goes to the empty instance.
example : cycleMedianToBlockMedian (bitEncode (([[1, 2], [1, 2], [2, 1]], 10) : Instance)) =
    bitEncode (([], 0) : Instance) := by
  simp [cycleMedianToBlockMedian]

-- The center `[1, 2]` has `3 + 3 + 1 = 7` cycles.
example : cycleMedianThreeLanguage (bitEncode (([[1, 2], [1, 2], [2, 1]], 7) : Instance)) =
    true := by
  simp only [cycleMedianThreeLanguage, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    Bool.and_eq_true, List.any_eq_true, List.mem_permutations, decide_eq_true_eq]
  exact ⟨⟨by decide, by decide⟩, [1, 2], by decide, by decide⟩

-- No center has more than `3 (n + 1) = 9` cycles.
example : cycleMedianThreeLanguage (bitEncode (([[1, 2], [1, 2], [2, 1]], 10) : Instance)) =
    false := by
  rw [cycleMedianThreeLanguage_eq]
  simp [cycleMedianToBlockMedian]
  decide

#print axioms within_blockInterchange_iff_realityDesireCycles
#print axioms even_sub_realityDesireCycles
#print axioms accepts_blockInterchange_median_iff
#print axioms cycleMedianThreeLanguage_eq
#print axioms sat_to_blockMedianThree_of_cycleMedian

end Cslib.Complexity.PermutationConsensus
