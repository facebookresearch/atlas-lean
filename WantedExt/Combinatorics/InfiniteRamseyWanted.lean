/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Basic

namespace MathlibExt.Combinatorics.InfiniteRamseyWanted

/-- **Infinite Ramsey theorem.** For positive integers `k` and `c`, every coloring of
the `k`-element subsets of an infinite set `X` with `c` colors is constant on the
`k`-element subsets of some infinite `Y ⊆ X`. The palette `Fin c` labels the colors
from zero rather than one.

Source: R. Diestel, *Graph Theory*, 5th edition, Graduate Texts in Mathematics 173,
Springer, 2017, Section 9.1, Theorem 9.1.2. -/
public theorem_wanted infinite_ramsey_subsets {α : Type*} (k c : ℕ)
    (hk : 0 < k) (hc : 0 < c) (X : Set α) (hX : X.Infinite)
    (χ : {s : Finset α // s.card = k ∧ (↑s : Set α) ⊆ X} → Fin c) :
    ∃ Y : Set α, Y ⊆ X ∧ Y.Infinite ∧
      ∃ i : Fin c, ∀ s, (↑s.1 : Set α) ⊆ Y → χ s = i

end MathlibExt.Combinatorics.InfiniteRamseyWanted
