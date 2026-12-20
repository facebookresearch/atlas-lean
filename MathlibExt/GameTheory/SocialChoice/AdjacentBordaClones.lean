/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Adjacent twin candidates in a Borda election -/

@[expose] public section
namespace MathlibExt.GameTheory.AdjacentBordaClones

open Finset

/-- **Pair-count Borda score on one ballot.** Count one point for each opponent ranked below
the chosen candidate. On a strict complete ballot this differs from the top-gets-$m$ Borda
convention by subtracting one point from every candidate on that ballot. The comparisons
and winners are unchanged. A strict ballot never gives a point for comparison with itself.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, p. 222, describes Borda points and their
pairwise interpretation. Here the last-place score is zero. -/
def score {X : Type*} [Fintype X] (r : X → X → Bool) (x : X) : ℕ := ∑ y, (r x y).toNat

/-- **Replace one candidate by an adjacent pair.** The original candidate is represented by
the extra element of an option type. Both new names occupy its position relative to every
outsider, and all outsider comparisons stay as before. A Boolean selects which of the two
names is higher. This extends any strict complete ballot by replacing a single entry, not
by allowing the copies to move independently in the ranking.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, p. 222, assigns scores from ballot ranks.
This adjacent-copy extension is defined here. -/
def twins {X : Type*} (r : Option X → Option X → Bool) (first : Bool) :
    Sum Bool X → Sum Bool X → Bool
  | .inl i, .inl j => i != j && i == first
  | .inl _, .inr y => r none (some y)
  | .inr x, .inl _ => r (some x) none
  | .inr x, .inr y => r (some x) (some y)

/-- **Twin and outsider scores on every ballot.** An outsider gains one pair-count point
exactly if it was above the cloned candidate. The higher twin gains one point over the old
candidate's score and the lower twin gains none. Thus after $N$ ballots, if the first twin
is placed higher $t$ times, their totals are the original score plus $t$ and $N-t$, while
all outsider totals are independent of the internal orders.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, p. 222, relates Borda points to pairwise
votes. The changes for adjacent copies are derived here. -/
theorem score_change {X : Type*} [Fintype X] (r : Option X → Option X → Bool)
    (irr : r none none = false)
    (f : Bool) :
    (∀ x, score (twins r f) (.inr x) = score r (some x) + (r (some x) none).toNat) ∧
      ∀ b, score (twins r f) (.inl b) = score r none + (if b=f then 1 else 0) := by
  constructor
  · intro x; unfold score; rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool]
    dsimp only [twins]; ac_rfl
  · intro b; unfold score; rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool]
    cases b <;> cases f <;> simp [twins, irr, add_comm]

/-- **Thresholds for two complementary totals.** Let $V$ be a finite set with $N$ elements and
let $S,A$ be natural numbers. Some subset $F$ of $V$ satisfies both $S+|F|\le A$ and
$S+(N-|F|)\le A$ exactly when $S+\lceil N/2\rceil\le A$, and every subset does exactly when
$S+N\le A$. Read with $V$ the ballots, $F$ the ballots placing the first twin higher, $S$ the
cloned candidate's total and $A$ an outsider's total, these are the conditions for the outsider
to tie or beat both twins under some, or every, choice of internal orders; the theorem proves
the arithmetic statement, not this reading.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, p. 222, uses Borda score totals. The two
thresholds are proved here. -/
theorem outsider {V : Type*} [Fintype V] (S A : ℕ) : let N := Fintype.card V
    let good := fun F : Finset V => S + F.card ≤ A ∧ S + (N - F.card) ≤ A
    ((∃ F, good F) ↔ S + (N + 1) / 2 ≤ A) ∧ ((∀ F, good F) ↔ S + N ≤ A) := by
  classical
  intro N good; have bound (F : Finset V) : F.card ≤ N := card_le_univ F
  constructor
  · constructor
    · rintro ⟨F, h, k⟩; have := bound F; omega
    · intro h; have half : N / 2 ≤ (univ : Finset V).card := by rw [card_univ]; dsimp [N]; omega
      obtain ⟨F, _, eq⟩ := exists_subset_card_eq half
      refine ⟨F, ?_⟩; dsimp [good]; rw [eq]; omega
  · constructor
    · intro h; have one := (h univ).1; simpa [N] using one
    · intro h F; have := bound F; dsimp [good]; omega

end MathlibExt.GameTheory.AdjacentBordaClones
