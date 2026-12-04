/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Fast winning strategies in a generalized van der Waerden game

Statements from Hannah Alpert, Liam Barham, Brian Freidin, Ian Tan, and
Alexandra Weiner, "Fast Winning Strategies in a Generalized van der Waerden
Game", *INTEGERS* 26 (2026), Article A40 (arXiv:2309.11367).

Fix a finite `S ⊆ ℕ`. Maker and Breaker alternately claim unclaimed natural
numbers, Maker first; Maker wins once his numbers contain a homothetic copy
`aS + b` with `a ∈ ℕ \ {0}` and `b ∈ ℤ` (`ContainsCopy`). Maker has a
`p`-move strategy when he can force a win with at most `p` selections
(`MakerWinsWithin S p ∅ ∅`; the recursion checks the win condition before
each Maker move, and Breaker answers each Maker move with any unclaimed
number).

From Section 5 on, the paper also compares finite sets of rationals: `B` is a
copy (resp. reflection) of `A` if `B = aA + b` with `a > 0` (resp. `a < 0`).
A set `S = {s₁ < ⋯ < sₙ}` is symmetric of type `(i, j)` (`i < j`) if
`S \ {sᵢ}` is a copy of `S \ {sⱼ}`. Indices here are zero-based through
`Finset.orderEmbOfFin`, so the paper's types `(1, n)`, `(2, n)`, `(1, n - 1)`
are `(0, n - 1)`, `(1, n - 1)`, `(0, n - 2)`.

Theorems 1 (van der Waerden) and 2 (Hales–Jewett) of the paper are quoted
classical results already available as `MetaMathlibExt.vanDerWaerden` and
Mathlib's `Combinatorics.Line.exists_mono_in_high_dimension`.
-/
module

import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Ring.Rat
public import MathlibExt.GameTheory.FastVanDerWaerdenGame
public import MathlibExt.Combinatorics.FastVanDerWaerdenGameIsSymmetricOfMakerWinsWithinCard
public import MathlibExt.Combinatorics.FastVanDerWaerdenGameMakerWinsWithinOfTree
public import MathlibExt.GameTheory.FastVanDerWaerdenGameFourMoves
public import MathlibExt.GameTheory.FastVanDerWaerdenGameFiveMoves
public import MathlibExt.Combinatorics.FastVanDerWaerdenGameSmallSets

set_option autoImplicit false

namespace MetaMathlibExt

namespace FastVanDerWaerdenGame

@[expose] public section

open Finset

/-- **Every finite set contains a copy of the empty set.** Every finite set $M$ of natural
numbers contains a homothetic copy of the empty set.

Source: Alpert, Barham, Freidin, Tan, and Weiner, *Fast Winning Strategies in a
Generalized van der Waerden Game*, INTEGERS 26 (2026), Article A40, Section 1. -/
theorem containsCopy_empty (M : Finset ℕ) : ContainsCopy ∅ M :=
  ⟨1, Nat.one_pos, 0, by simp⟩

/-- **Winning within zero moves.** Let $S$ be a finite set of natural numbers, and let $M$ and
$B$ be finite sets of natural numbers. Maker wins the $S$-game within $0$ moves from the position
where Maker has claimed $M$ and Breaker has claimed $B$ if and only if $M$ contains a copy
$aS + b = \{as + b : s \in S\}$ of $S$, where $a$ is a positive integer and $b$ is an integer.

Source: Alpert, Barham, Freidin, Tan, and Weiner, *Fast Winning Strategies in a
Generalized van der Waerden Game*, INTEGERS 26 (2026), Article A40, Section 5. -/
theorem makerWinsWithin_zero (S M B : Finset ℕ) :
    MakerWinsWithin S 0 M B ↔ ContainsCopy S M := Iff.rfl

/-- **Every finite set of rationals is a copy of itself.** For every finite set $A$ of rational
numbers, $A$ is a copy of $A$.

Source: Alpert, Barham, Freidin, Tan, and Weiner, *Fast Winning Strategies in a
Generalized van der Waerden Game*, INTEGERS 26 (2026), Article A40, Section 5. -/
theorem isRatCopy_refl (A : Finset ℚ) : IsRatCopy A A :=
  ⟨1, 0, one_pos, by simp⟩

/-- **The zero-geometric set $S_2(1, k)$ is $\{0\}$.** For every rational number $k$, the
zero-geometric set $S_2(1, k)$ equals $\{0\}$.

Source: Alpert, Barham, Freidin, Tan, and Weiner, *Fast Winning Strategies in a
Generalized van der Waerden Game*, INTEGERS 26 (2026), Article A40,
Definition 3. -/
theorem zeroGeometricSet_one (k : ℚ) : zeroGeometricSet 1 k = {0} := by
  simp [zeroGeometricSet]

/-- **The zero-geometric set $S_2(n + 2, k)$.** For every natural number $n$ and every rational
$k$, $S_2(n + 2, k) = \{0\} \cup \{k^i : 0 \le i \le n\} = \{0, 1, k, \dots, k^n\}$.

Source: Alpert, Barham, Freidin, Tan, and Weiner, *Fast Winning Strategies in a
Generalized van der Waerden Game*, INTEGERS 26 (2026), Article A40,
Definition 3. -/
theorem zeroGeometricSet_add_two (n : ℕ) (k : ℚ) :
    zeroGeometricSet (n + 2) k = insert 0 ((range (n + 1)).image fun i => k ^ i) := rfl

/-- **Maker cannot win the $S$-game in $|S|$ moves when $|S| \ge 5$.** If $S$ is a finite
set of natural numbers with $|S| \ge 5$, then, starting from the position where no number has
been claimed, Maker does not win the $S$-game within $|S|$ moves.

Source: Alpert, Barham, Freidin, Tan, and Weiner, *Fast Winning Strategies in a
Generalized van der Waerden Game*, INTEGERS 26 (2026), Article A40, Theorem 5
(`integers-2026-A40-thm-5`). -/
public theorem_wanted not_makerWinsWithin_card_of_five_le (S : Finset ℕ)
    (hS : 5 ≤ S.card) :
    ¬ MakerWinsWithin S S.card ∅ ∅



end

end FastVanDerWaerdenGame

end MetaMathlibExt
