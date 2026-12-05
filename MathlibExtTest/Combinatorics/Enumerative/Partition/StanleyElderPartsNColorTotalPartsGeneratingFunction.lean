/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderPartsNColorTotalPartsGeneratingFunction

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.StanleyElderPartsNColorTotalPartsGeneratingFunction

open MetaMathlibExt PowerSeries
open scoped PowerSeries.WithPiTopology

-- The only 1-color partition of 1 is the single part, which is odd.
example : (∑ s ∈ (nColorPartitions 1).filter (fun s => Odd s.card), s.card) = 1 ∧
    (∑ s ∈ (nColorPartitions 1).filter (fun s => Even s.card), s.card) = 0 := by
  decide

-- The partitions of 2 are `2_1`, `2_2` (odd) and `1_1 + 1_1` (even).
example : (∑ s ∈ (nColorPartitions 2).filter (fun s => Odd s.card), s.card) = 2 ∧
    (∑ s ∈ (nColorPartitions 2).filter (fun s => Even s.card), s.card) = 2 := by
  decide +kernel

-- At size 3, the three singletons and `1_1 + 1_1 + 1_1` are odd, the two `2 + 1` even.
example : (∑ s ∈ (nColorPartitions 3).filter (fun s => Odd s.card), s.card) = 6 ∧
    (∑ s ∈ (nColorPartitions 3).filter (fun s => Even s.card), s.card) = 4 := by
  decide +kernel

-- The unsigned coefficient series takes the value `6 + 4 = 10` at `n = 3`.
example : PowerSeries.coeff 3 (PowerSeries.mk fun n =>
    ((∑ s ∈ (nColorPartitions n).filter (fun s => Odd s.card), s.card : ℕ) : ℚ) +
      ((∑ s ∈ (nColorPartitions n).filter (fun s => Even s.card), s.card : ℕ) : ℚ)) = 10 := by
  rw [PowerSeries.coeff_mk]
  decide +kernel

-- The signed coefficient series takes the value `6 - 4 = 2` at `n = 3`.
example : PowerSeries.coeff 3 (PowerSeries.mk fun n =>
    ((∑ s ∈ (nColorPartitions n).filter (fun s => Odd s.card), s.card : ℕ) : ℚ) -
      ((∑ s ∈ (nColorPartitions n).filter (fun s => Even s.card), s.card : ℕ) : ℚ)) = 2 := by
  rw [PowerSeries.coeff_mk]
  decide +kernel

-- The unsigned identity, scaled by an arbitrary power series.
example (c : ℚ⟦X⟧) :
    (∑' m : ℕ, ((m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (m + 1) * (1 - X ^ (m + 1))⁻¹) * c =
      ((∏' m : ℕ, (1 - X ^ (m + 1)) ^ (m + 1) : ℚ⟦X⟧) *
        PowerSeries.mk fun n =>
          ((∑ s ∈ (nColorPartitions n).filter (fun s => Odd s.card), s.card : ℕ) : ℚ) +
            ((∑ s ∈ (nColorPartitions n).filter (fun s => Even s.card), s.card : ℕ) : ℚ)) * c := by
  rw [nColor_totalParts_generatingFunction.1]

-- The signed identity, scaled by an arbitrary power series.
example (c : ℚ⟦X⟧) :
    (∑' m : ℕ, ((m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (m + 1) * (1 + X ^ (m + 1))⁻¹) * c =
      ((∏' m : ℕ, (1 + X ^ (m + 1)) ^ (m + 1) : ℚ⟦X⟧) *
        PowerSeries.mk fun n =>
          ((∑ s ∈ (nColorPartitions n).filter (fun s => Odd s.card), s.card : ℕ) : ℚ) -
            ((∑ s ∈ (nColorPartitions n).filter (fun s => Even s.card), s.card : ℕ) : ℚ)) * c := by
  rw [nColor_totalParts_generatingFunction.2]

end MathlibExtTest.Combinatorics.Enumerative.Partition.StanleyElderPartsNColorTotalPartsGeneratingFunction
