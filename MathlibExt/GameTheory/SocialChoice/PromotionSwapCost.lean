/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-! # Promotions of one candidate across two opponents -/

@[expose] public section
namespace MathlibExt.GameTheory.PromotionSwapCost

/-- **Pairwise gains realized by upward moves.** Fix a target in a three-candidate election.
Of the relevant ballots, $u,v$ have only the first or only the second opponent above it.
On $x$ ballots both are above and the first is closer; on $y$ both are above and the second
is closer. Other ballots already rank the target top. Each edit swaps the target up one
place. The possible increments of its two support counts are $a,b$. Crossing the farther
opponent on a ballot also crosses its nearer opponent and costs two swaps altogether.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.5, p. 220, gives the pairwise winner criterion; the
Chapter 13 notes, p. 229, describe Dodgson's rule, which counts adjacent transpositions within
ballots. -/
def Feasible (u v x y a b : ℕ) := ∃ s t i j k l : ℕ,
  s ≤ u ∧ t ≤ v ∧ i ≤ x ∧ j ≤ i ∧ k ≤ y ∧ l ≤ k ∧ a=s + i + l ∧ b=t + j + k

/-- **Exact crossing-count region.** A pair of requested increments is attainable if and
only if $a≤u+x+y$, $b≤v+x+y$, $a≤b+u+x$ and $b≤a+v+y$. This accounts for the order of the
opponents, not just the initial number of ballots on which each beats the target. The cost
of attaining exact increments is $a+b$, including when either increment is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.5, p. 220, gives the pairwise winner criterion.
The integer promotion region is proved here. -/
theorem crossing (u v x y a b : ℕ) : Feasible u v x y a b ↔
    a ≤ u + x + y ∧ b ≤ v + x + y ∧ a ≤ b + u + x ∧ b ≤ a + v + y := by
  constructor
  · rintro ⟨s, t, i, j, k, l, h⟩; omega
  · rintro ⟨ha, hb, h₁, h₂⟩
    let l := a - (u + x); let j := b - (v + y)
    let i := min x (a - l); let k := min y (b - j)
    refine ⟨a - l - i, b - j - k, i, j, k, l, ?_⟩
    dsimp only [i, j, k, l]; omega

/-- **Least number of edits to reach simultaneous pairwise quotas.** Suppose the target
needs at least $a$ extra votes against its first opponent and $b$ against its second, where
neither deficit exceeds the total crossable votes against that opponent. Its minimum cost
is $\max(a,b-v-y)+\max(b,a-u-x)$, with each natural subtraction truncated at zero.
In particular the individual deficits alone need not sum to the correct cost. The excess
is forced by ballots that put the needed opponent two positions above the target.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.5, p. 220, describes pairwise contests; the Chapter 13
notes, p. 229, describe Dodgson's rule, which counts adjacent transpositions within ballots.
The quota cost and attaining increments are proved here. -/
theorem minimum_cost (u v x y a b : ℕ) (ha : a ≤ u + x + y) (hb : b ≤ v + x + y) :
    let A := max a (b - (v + y)); let B := max b (a - (u + x))
    Feasible u v x y A B ∧ IsLeast {n : ℕ | ∃ i j, Feasible u v x y i j ∧ a ≤ i ∧ b ≤ j ∧ n=i + j}
      (A + B) := by
  intro A B
  have fit : Feasible u v x y A B := (crossing ..).2 (by dsimp [A, B]; omega)
  refine ⟨fit,⟨⟨A, B, fit, le_max_left .., le_max_left .., rfl⟩, ?_⟩⟩
  rintro _ ⟨i, j, h, ai, bj, rfl⟩; have := (crossing ..).1 h; dsimp [A, B]; omega

end MathlibExt.GameTheory.PromotionSwapCost
