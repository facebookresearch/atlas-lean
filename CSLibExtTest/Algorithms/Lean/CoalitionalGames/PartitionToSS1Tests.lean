/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.CoalitionalGames.SS1Complexity
import Mathlib.Tactic.NormNum

/-! Clients of Matsui and Matsui's instance map and of the conditional complexity statements:
the PARTITION instances `(3, 1, 1, 1)` and `(3, 3, 2)`. -/

open Finset
open Cslib.Algorithms.Lean.CoalitionalGames
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.WeightedVoting

open MetaMathlibExt MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.Partition
open Cslib.Complexity

namespace Cslib.Algorithms.Lean.CoalitionalGames.PartitionToSS1Tests

#check @shapleyFormula_ss1_pos_iff
#check @positivePower_ss1_iff
#check @partitionFeasible_iff_isSS1Yes
#check @partitionDec_eq_ss1Dec_ss1Reduce
#check @ss1Dec_npHard_of_isPolyTime
#check @ss1Dec_mem_P_iff_of_isPolyTime
#check @NPComplete.mem_P_iff_P_eq_NP

/-! ### Matsui and Matsui's reduction on `(3, 1, 1, 1)` and `(3, 3, 2)` -/

/-- `(3, 1, 1, 1)` splits as `3 | 1 + 1 + 1`, so the last voter of `[4; 3, 1, 1, 1, 1]` has
positive power. -/
example : 0 < shapleyFormula (weightedGame (ss1Weights [3, 1, 1, 1]).get
    (majorityQuota (ss1Weights [3, 1, 1, 1])) (majorityQuota_pos _)) (ss1Player [3, 1, 1, 1]) :=
  (shapleyFormula_ss1_pos_iff _ (by decide)).2 ⟨[3], by decide, by decide⟩

/-- The quota is the strict-majority quota `⌊7 / 2⌋ + 1 = 4`. -/
example : majorityQuota (ss1Weights [3, 1, 1, 1]) = 4 := by decide

/-- `(3, 3, 2)` has no half-sum sublist, so the last voter of `[5; 3, 3, 2, 1]` has no power. -/
example : ¬ 0 < shapleyFormula (weightedGame (ss1Weights [3, 3, 2]).get
    (majorityQuota (ss1Weights [3, 3, 2])) (majorityQuota_pos _)) (ss1Player [3, 3, 2]) := by
  rw [shapleyFormula_ss1_pos_iff _ (by decide)]
  rintro ⟨ys, hys, hsum⟩
  have : ∀ zs ∈ ([3, 3, 2] : List ℕ).sublists, 2 * zs.sum ≠ 8 := by decide
  exact this ys (List.mem_sublists.2 hys) hsum

/-- The sorted SS1 form: `3 ≥ 3 ≥ 2 ≥ 1`. -/
example : (ss1Weights [3, 3, 2]).Pairwise (· ≥ ·) :=
  ss1Weights_sorted _ (by decide) (by decide)

/-! ### The bitstring map -/

/-- The even branch on an unsorted list with a zero: `(1, 0, 3, 2)` has total `6` and the half-sum
sublist `[3]`, so its image is an SS1 yes-instance. -/
example : IsSS1Yes (partitionToSS1 [1, 0, 3, 2]) :=
  (partitionFeasible_iff_isSS1Yes _).1 ⟨[3], by decide, by decide⟩

/-- The even branch discards the zero, sorts the two remaining weights, and appends `1`. -/
example : partitionToSS1 [1, 0, 3] = [3, 1, 1] := by
  rw [partitionToSS1, ite_eq_left (show Even ([1, 0, 3] : List ℕ).sum from ⟨2, rfl⟩), ss1Weights]
  change ([1, 3] : List ℕ).mergeSort (fun x y => decide (y ≤ x)) ++ [1] = [3, 1, 1]
  rw [List.mergeSort_pair]
  decide

/-- `(1, 0, 3)` has even total `4` but no sublist summing to `2`, so its image is not. -/
example : ¬ IsSS1Yes (partitionToSS1 [1, 0, 3]) := by
  rw [← partitionFeasible_iff_isSS1Yes]
  rintro ⟨s, hs, hsum⟩
  have : ∀ zs ∈ ([1, 0, 3] : List ℕ).sublists, zs.sum * 2 ≠ 4 := by decide
  exact this s (List.mem_sublists.2 hs) hsum

/-- An odd total goes to the fixed no-instance. -/
example : partitionToSS1 [3, 3, 1] = [2, 1] := by decide +kernel

/-- On canonical encodings SS1 answers PARTITION: `(3, 1, 1, 1)` is a yes-instance. -/
example : ss1Dec (ss1Reduce (BitstringEncoding.bitEncode ([3, 1, 1, 1] : List ℕ))) = true := by
  rw [← partitionDec_eq_ss1Dec_ss1Reduce, partitionDec_bitEncode]
  exact ⟨[3], by decide, by decide⟩

/-- and `(3, 3, 2)` is a no-instance. -/
example : ss1Dec (ss1Reduce (BitstringEncoding.bitEncode ([3, 3, 2] : List ℕ))) = false := by
  rw [← partitionDec_eq_ss1Dec_ss1Reduce, ← Bool.not_eq_true, partitionDec_bitEncode]
  rintro ⟨s, hs, hsum⟩
  have : ∀ zs ∈ ([3, 3, 2] : List ℕ).sublists, zs.sum * 2 ≠ 8 := by decide
  exact this s (List.mem_sublists.2 hs) hsum

end Cslib.Algorithms.Lean.CoalitionalGames.PartitionToSS1Tests
