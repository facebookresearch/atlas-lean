/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoalitionalManipulationBorda
public import CSLibExt.Computability.Complexity.Karp.PartitionComplete

/-!
# Tests for Borda manipulation: the reduction from PARTITION and membership in NP

* With PARTITION's NP-completeness, the reduction gives NP-hardness, and with membership in NP,
  NP-completeness.
* The image of the PARTITION instance `[1, 1]`, with nonmanipulator votes `([1, 2, 0], 4)`,
  `([2, 1, 0], 4)` and `([0, 2, 1], 1)` and manipulator weights `4, 4`, is a yes-instance: the
  manipulators vote `[0, 1, 2]` and `[0, 2, 1]`, and candidate `0` scores `18` against `16` and
  `17`.
* The image of an undecodable bit string, with weights `2` in place of `4` and no manipulators,
  is a no-instance: candidate `1` has `6` points and candidate `0` has `2`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda.Tests

open MetaMathlibExt.Complexity.NPComplete.Partition

example : Cslib.Complexity.NPHard coalitionalManipulationBordaDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed partition_npComplete.2
    partitionDec_polyManyOneRed_coalitionalManipulationBorda

example : Cslib.Complexity.NPComplete coalitionalManipulationBordaDec :=
  Cslib.Complexity.NPComplete.mk coalitionalManipulationBorda_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed partition_npComplete.2
      partitionDec_polyManyOneRed_coalitionalManipulationBorda)

example : CoalitionalManipulationBordaFeasible
    ([([1, 2, 0], 4), ([2, 1, 0], 4), ([0, 2, 1], 1)], [4, 4], 0) := by
  refine ⟨[[0, 1, 2], [0, 2, 1]], rfl, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp only [IsRanking] <;> decide
  · decide

example : ¬ CoalitionalManipulationBordaFeasible
    ([([1, 2, 0], 2), ([2, 1, 0], 2), ([0, 2, 1], 1)], [], 0) := by
  rintro ⟨T, hT, -, h⟩
  rw [List.length_eq_zero_iff.mp hT] at h
  exact absurd (h 1 (by decide) (by decide)) (by decide)

end MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda.Tests
