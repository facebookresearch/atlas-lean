/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderPartsNColorOddPartitionPartsByParityGeneratingFunction

/-!
# Tests for parts of n-color partitions into odd parts, by parity

We check the odd and even part-counts on the small non-degenerate cases `n = 2` and `n = 3`,
and we combine the two generating-function identities into a single equation.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.StanleyElderPartsNColorOddPartitionPartsByParityGeneratingFunction

open MetaMathlibExt

-- `n = 3`: four odd partitions, all with an odd number of parts.
theorem oddParts_oddCount_three :
    (∑ s ∈ (nColorPartitions 3).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card),
      s.card : ℕ) = 6 := by
  decide +kernel

theorem oddParts_evenCount_three :
    (∑ s ∈ (nColorPartitions 3).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card),
      s.card : ℕ) = 0 := by
  decide +kernel

-- `n = 2`: one odd partition, with an even number of parts.
theorem oddParts_oddCount_two :
    (∑ s ∈ (nColorPartitions 2).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card),
      s.card : ℕ) = 0 := by
  decide +kernel

theorem oddParts_evenCount_two :
    (∑ s ∈ (nColorPartitions 2).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card),
      s.card : ℕ) = 2 := by
  decide +kernel

-- Adding the two generating-function identities.
theorem generatingFunctions_add :
    ((∑' m : ℕ, ((2 * m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (2 * m + 1) * (1 - X ^ (2 * m + 1))⁻¹) +
      (∑' m : ℕ, ((2 * m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (2 * m + 1) * (1 + X ^ (2 * m + 1))⁻¹))
      = (((∏' m : ℕ, (1 - X ^ (2 * m + 1)) ^ (2 * m + 1) : ℚ⟦X⟧) *
          PowerSeries.mk fun n =>
            ((∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card), s.card :
              ℕ) : ℚ) +
            ((∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card),
              s.card : ℕ) : ℚ)) +
        ((∏' m : ℕ, (1 + X ^ (2 * m + 1)) ^ (2 * m + 1) : ℚ⟦X⟧) *
          PowerSeries.mk fun n =>
            ((∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card), s.card :
              ℕ) : ℚ) -
            ((∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card),
              s.card : ℕ) : ℚ))) := by
  have h := nColor_oddPartitionParts_byParity_generatingFunction
  rw [h.1, h.2]

end MathlibExtTest.Combinatorics.Enumerative.Partition.StanleyElderPartsNColorOddPartitionPartsByParityGeneratingFunction
