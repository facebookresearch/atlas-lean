/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Basic.ExistsUnique
import Mathlib.Tactic

/-! # The reply graph of two-row Chomp -/

@[expose] public section
namespace MathlibExt.GameTheory.TwoRowChomp

/-- **A safe bite from a two-row diagram.** The lower row has length $a≥1$, including its
poisoned leftmost square, and the upper has length $b≤a$. Truncating the lower row to a
positive $c<a$ leaves $\min(b,c)$ above it. Truncating just the upper row leaves any $d<b$.
The diagram with only the poison has no safe move.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 1.0.1, p. 12, defines Chomp on a
rectangle. The row-length representation of its two-row subgames is defined here. -/
def Move (a b c d : ℕ) : Prop :=
  (0 < c ∧ c < a ∧ d = min b c) ∨ (c=a ∧ d<b)

/-- **Every winning two-row Chomp position has just one winning bite.** For $a≥1$ and $b≤a$
the previous player wins precisely on shapes $(b+1,b)$. These shapes have no move to one
another. From a square the unique move to this set removes the last upper square; when the
lower row leads by at least two it must be reduced to $b+1$. The characterization includes
the terminal shape $(1,0)$, and every move strictly reduces the total size.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 1.1.7, p. 15, gives a first-player win on
nontrivial rectangular starts. The two-row kernel and uniqueness of the winning bite for
arbitrary remaining diagrams are proved here. -/
theorem reply (a b : ℕ) (ha : 0 < a) (hb : b ≤ a) :
    (∀ c d, Move a b c d → 0 < c ∧ d ≤ c ∧ c + d < a + b) ∧
    (a=b + 1 ↔ ∀ c d, Move a b c d → c ≠ d + 1) ∧
    (a ≠ b + 1 → ∃! p : ℕ × ℕ, Move a b p.1 p.2 ∧ p.1=p.2 + 1) := by
  have kernel (c d : ℕ) : Move a b c d ∧ c=d + 1 ↔
      (a=b ∧ c=a ∧ d=a - 1) ∨ (b + 1<a ∧ c=b + 1 ∧ d=b) := by
    unfold Move; omega
  refine ⟨?_, ?_, ?_⟩
  · intro c d h; unfold Move at h; omega
  · constructor
    · intro eq c d h win; have := (kernel c d).1 ⟨h, win⟩; omega
    · intro no; by_contra bad
      rcases Nat.eq_or_lt_of_le hb with eq|lt
      · obtain ⟨mv, e⟩ := (kernel a (a - 1)).2 (Or.inl ⟨eq.symm, rfl, rfl⟩); exact no _ _ mv e
      · obtain ⟨mv, e⟩ := (kernel (b + 1) b).2 (Or.inr ⟨by omega, rfl, rfl⟩); exact no _ _ mv e
  · intro bad; by_cases eq : a=b
    · refine ⟨(a, a - 1), (kernel ..).2 (Or.inl ⟨eq, rfl, rfl⟩), ?_⟩
      rintro ⟨c, d⟩ h; obtain h := (kernel c d).1 h; apply Prod.ext <;> dsimp <;> omega
    · refine ⟨(b + 1, b), (kernel ..).2 (Or.inr ⟨by omega, rfl, rfl⟩), ?_⟩
      rintro ⟨c, d⟩ h; obtain h := (kernel c d).1 h; apply Prod.ext <;> dsimp <;> omega

/-- **Exactly two routes between losing diagrams in two plies.** From $(b+1,b)$ the possible
intermediate diagrams on a two-move path to $(j+1,j)$, for $j<b$, are precisely $(b+1,j)$
and $(j+1,j+1)$. They are different: the first move is an upper bite in the former case and
a lower bite in the latter. There is no such path for $j≥b$. This describes all replies, not
just a way of winning from a rectangular starting bar.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 1.0.1, p. 12, gives the bite rule.
The exact two-step graph of the two-row losing diagrams is proved here. -/
theorem two_plies (b j c d : ℕ) : Move (b + 1) b c d ∧ Move c d (j + 1) j ↔
    j < b ∧ ((c=b + 1 ∧ d=j) ∨ (c=j + 1 ∧ d=j + 1)) := by unfold Move; omega

end MathlibExt.GameTheory.TwoRowChomp
