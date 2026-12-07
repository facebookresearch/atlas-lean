/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TruncatedOrderEpistasis

@[expose] public section

open Domains.Biology.PopulationGenetics.TruncatedOrderEpistasis

namespace DomainsTest.Biology.PopulationGenetics.TruncatedOrderEpistasis

/-- Mutation `0` is present in the variant `{0}` and absent from the germline `∅`. -/
example : mutationIndicator 2 {0} 0 = 1 ∧ mutationIndicator 2 ∅ 0 = 0 := by
  simp [mutationIndicator]

/-- At order `0` the noiseless phenotype of any variant is the intercept `β_∅`. -/
example (β : Variant 2 → ℝ) (s : Variant 2) : interactionValue 2 0 β s = β ∅ := by
  simp only [interactionValue, Nat.le_zero, Finset.card_eq_zero]
  rw [Finset.filter_eq' s.powerset ∅]
  simp

end DomainsTest.Biology.PopulationGenetics.TruncatedOrderEpistasis
