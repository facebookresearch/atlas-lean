/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SpragueGrundy
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.BoundedOrder.Basic

/-!
# Chomp on rectangular boards

Positions record only the edible squares. The lower-left corner is therefore absent even from
the initial position, and taking the last edible square leaves no legal reply.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Chomp

open MetaMathlibExt.SpragueGrundy

variable {m n : ℕ}

/-- **A bite in Chomp.** In a board of $m+1$ columns and $n+1$ rows, take coordinates from the
lower left. For remaining squares $P$ and a square $c$, keep just the elements of $P$ that are
strictly to the left of $c$ or strictly below it. When $c$ lies in $P$, these are the squares
left by a bite at $c$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Example 1.0.1. -/
def bite (p : Finset (Fin (m + 1) × Fin (n + 1))) (c : Fin (m + 1) × Fin (n + 1)) :=
  p.filter fun x => ¬ c ≤ x

/-- **Rectangular Chomp.** Start with a rectangle of $m+1$ columns and $n+1$ rows. All squares
are edible except the lower-left corner. On each turn a player chooses a remaining edible square
and removes it and every remaining square weakly above and weakly to its right. Taking the last
edible square wins; a player facing no edible square loses.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Example 1.0.1. -/
def game (m n : ℕ) : ImpartialGame where
  Pos := Finset (Fin (m + 1) × Fin (n + 1))
  eqDec := inferInstance
  moves p := p.image (bite p)
  rank := Finset.card
  rank_lt p _ h := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
    exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨c, hc, fun hn => hn le_rfl⟩)
  start := Finset.univ.erase (0, 0)

/-- **The next player wins on a nontrivial Chomp rectangle.** In a game on an $(m+1)$ by
$(n+1)$ board, suppose the remaining bar is a rectangle from the lower-left corner to a square
$t$, with all its squares edible except the lower-left corner. If $t$ is not the lower-left
corner, the player to move can force a win. This includes single-row and single-column bars.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Theorem 1.1.7. -/
theorem not_isP_rectangle (t : Fin (m + 1) × Fin (n + 1)) (ht : t ≠ (0, 0)) :
    ¬ IsP (game m n) ((Finset.univ.filter (· ≤ t)).erase (0, 0)) := by
  let p := (Finset.univ.filter (· ≤ t)).erase (0, 0)
  have hcorner : t ∈ p := by simp [p, ht]
  have htMove : bite p t ∈ p.image (bite p) := Finset.mem_image_of_mem _ hcorner
  intro hp
  apply (isP_iff _ _).mp hp (bite p t) htMove
  apply (isP_iff _ _).mpr
  intro (q : Finset (Fin (m + 1) × Fin (n + 1))) hq
  change q ∈ (bite p t).image (bite (bite p t)) at hq
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hq
  have hcp : c ∈ p := (Finset.mem_filter.mp hc).1
  have hct : c ≤ t := (Finset.mem_filter.mp (Finset.mem_erase.mp hcp).2).2
  -- The second bite would already have removed the corner, so it achieves the same result
  -- when played directly on the rectangle.
  have same : bite (bite p t) c = bite p c := by
    ext x
    simp only [bite, Finset.mem_filter]
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx =>
      ⟨⟨hx.1, fun htx => hx.2 (hct.trans htx)⟩, hx.2⟩⟩
  rw [same]
  have hcMove : bite p c ∈ p.image (bite p) := Finset.mem_image_of_mem _ hcp
  exact (isP_iff _ _).mp hp _ hcMove

end MathlibExt.GameTheory.Chomp
