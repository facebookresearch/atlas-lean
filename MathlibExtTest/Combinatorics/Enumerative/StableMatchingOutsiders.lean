/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.StableMatchingOutsiders

namespace MetaMathlibExt.StableMatchingSequences

private abbrev OutsideRankings (n k : ℕ) :=
  {MW : (Fin (n - k) → Equiv.Perm (Fin n)) × (Fin (n - k) → Equiv.Perm (Fin n)) //
    ∀ a b : Fin (n - k),
      ¬ (((MW.1 a).symm ⟨k + b.val, by have := b.isLt; omega⟩ : ℕ) = 0 ∧
        ((MW.2 b).symm ⟨k + a.val, by have := a.isLt; omega⟩ : ℕ) = 0)}

-- A single man and woman who rank each other first leave no valid choice.
example : (Nat.card (OutsideRankings 1 0) : ℤ) = 0 :=
  (outside_no_soulmates_card 1 0).trans (by decide)

example : (Nat.card (OutsideRankings 2 0) : ℤ) = 2 :=
  (outside_no_soulmates_card 2 0).trans (by decide)

example : (Nat.card (OutsideRankings 2 1) : ℤ) = 3 :=
  (outside_no_soulmates_card 2 1).trans (by decide)

example : (Nat.card (OutsideRankings 3 1) : ℤ) = 752 :=
  (outside_no_soulmates_card 3 1).trans (by decide)

-- When `k` exceeds `n` there are no outsiders and one empty family of rankings.
example : (Nat.card (OutsideRankings 2 5) : ℤ) = 1 :=
  (outside_no_soulmates_card 2 5).trans (by decide)

example : (Nat.card (OutsideRankings 0 0) : ℤ) = 1 :=
  (outside_no_soulmates_card 0 0).trans (by decide)

end MetaMathlibExt.StableMatchingSequences
