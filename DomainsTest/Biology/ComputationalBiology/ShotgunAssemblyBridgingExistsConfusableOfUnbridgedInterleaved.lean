/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.ShotgunAssemblyBridgingExistsConfusableOfUnbridgedInterleaved

/-!
# Tests for unbridged interleaved repeats leaving the observed reads unchanged

The sequence `[0, 0, 1, 7, 7, 2, 8, 8, 1, 9, 9, 2, 3, 3, 3]` carries `A = [1]` at `2, 8` and
`B = [2]` at `5, 11`, both maximal since the letters around the two copies differ. With read
length `3`, the copies are bridged exactly from the starts `1, 4, 7, 10`, so
`T = [0, 2, 3, 5, 6, 8, 9, 11, 12]` leaves every copy unbridged while starting a read in each
of the nine blocks of the sequence. The theorem applies and yields a distinct sequence of the
same length carrying the same reads.
-/

namespace DomainsTest.Biology.ComputationalBiology
namespace ShotgunAssemblyBridgingExistsConfusableOfUnbridgedInterleaved

open Domains.Biology.ComputationalBiology.ShotgunAssemblyBridgingExistsConfusableOfUnbridgedInterleaved
open Domains.Biology.ComputationalBiology.UniqueLmerAbundance (lmer)

example : ∃ s' : List ℕ, s' ≠ [0, 0, 1, 7, 7, 2, 8, 8, 1, 9, 9, 2, 3, 3, 3] ∧ s'.length = 15 ∧
    ∃ T' : List ℕ, T'.length = 9 ∧ (∀ t' ∈ T', t' + 3 ≤ s'.length) ∧
      T'.map (fun t => lmer 3 s' t) = [0, 2, 3, 5, 6, 8, 9, 11, 12].map
        (fun t => lmer 3 [0, 0, 1, 7, 7, 2, 8, 8, 1, 9, 9, 2, 3, 3, 3] t) := by
  exact exists_confusable_of_unbridged_interleaved (α := ℕ)
    (s := [0, 0, 1, 7, 7, 2, 8, 8, 1, 9, 9, 2, 3, 3, 3]) (A := [1]) (B := [2]) (L := 3)
    (t₁ := 2) (t₂ := 5) (t₃ := 8) (t₄ := 11) [0, 2, 3, 5, 6, 8, 9, 11, 12]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

example : ∃ s' : List ℕ, s' ≠ [0, 0, 1, 7, 7, 2, 8, 8, 1, 9, 9, 2, 3, 3, 3] ∧
    s'.length = 15 := by
  obtain ⟨s', hne, hlen, -⟩ := exists_confusable_of_unbridged_interleaved (α := ℕ)
    (s := [0, 0, 1, 7, 7, 2, 8, 8, 1, 9, 9, 2, 3, 3, 3]) (A := [1]) (B := [2]) (L := 3)
    (t₁ := 2) (t₂ := 5) (t₃ := 8) (t₄ := 11) [0, 2, 3, 5, 6, 8, 9, 11, 12]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨s', hne, hlen⟩

end ShotgunAssemblyBridgingExistsConfusableOfUnbridgedInterleaved
end DomainsTest.Biology.ComputationalBiology
