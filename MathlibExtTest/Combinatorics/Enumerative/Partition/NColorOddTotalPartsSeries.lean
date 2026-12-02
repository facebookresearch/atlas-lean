/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.NColorOddTotalPartsSeries

open MetaMathlibExt PowerSeries
open scoped PowerSeries.WithPiTopology

example : (∑ s ∈ (nColorPartitions 3).filter (fun s => ∀ p ∈ s, Odd p.1), s.card) = 6 := by
  decide

example : (∑ s ∈ (nColorPartitions 4).filter (fun s => ∀ p ∈ s, Odd p.1), s.card) = 10 := by
  decide

example :
    PowerSeries.coeff 3
      (∑' m : ℕ, ((2 * m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (2 * m + 1) *
        (1 - X ^ (2 * m + 1))⁻¹) =
    PowerSeries.coeff 3
      ((∏' m : ℕ, (1 - X ^ (2 * m + 1)) ^ (2 * m + 1) : ℚ⟦X⟧) *
        PowerSeries.mk fun n =>
          ((∑ s ∈ (nColorPartitions n).filter (fun s => ∀ p ∈ s, Odd p.1), s.card : ℕ) : ℚ)) := by
  exact congrArg (fun F : ℚ⟦X⟧ => PowerSeries.coeff 3 F)
    nColor_oddPartitionParts_generatingFunction
