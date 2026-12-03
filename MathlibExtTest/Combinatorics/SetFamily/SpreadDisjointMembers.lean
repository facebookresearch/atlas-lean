/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SetFamily.SpreadDisjointMembers

/-! # Tests for disjoint members of spread families -/

open Finset SetFamily

namespace MathlibExtTest.Combinatorics.SetFamily.SpreadDisjointMembers

-- For sets of size at most one the threshold is `64 r`: a nonzero relatively `128`-spread multiset
-- of nonempty sets of size at most one has two distinct disjoint members.
example {α : Type*} [Finite α] {F : Multiset (Finset α)} {κ : Set.Ioi (1 : ℝ)} (hF : F ≠ 0)
    (hne : ∀ A ∈ F, A.Nonempty) (h1 : ∀ A ∈ F, #A ≤ 1) (hs : IsRelSpread F κ)
    (hκ : (128 : ℝ) ≤ κ) : ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ Disjoint A B := by
  obtain ⟨G, hG, hGF, hd⟩ := exists_pairwiseDisjoint_of_isRelSpread (r := 2) hF hne h1 hs
    (by simp; linarith)
  obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.1 (by omega : 1 < #G)
  exact ⟨A, hGF A hA, B, hGF B hB, hAB, hd hA hB hAB⟩

-- With `r = 0` the bound is vacuous and the empty subfamily is returned.
example {α : Type*} [Finite α] {F : Multiset (Finset α)} {κ : Set.Ioi (1 : ℝ)} {ℓ : ℕ}
    (hF : F ≠ 0) (hne : ∀ A ∈ F, A.Nonempty) (hℓ : ∀ A ∈ F, #A ≤ ℓ) (hs : IsRelSpread F κ) :
    ∃ G : Finset (Finset α), #G = 0 ∧ (∀ A ∈ G, A ∈ F) ∧
      (G : Set (Finset α)).PairwiseDisjoint id :=
  exists_pairwiseDisjoint_of_isRelSpread hF hne hℓ hs
    (by simpa using (zero_lt_one.trans κ.2).le)

end MathlibExtTest.Combinatorics.SetFamily.SpreadDisjointMembers
