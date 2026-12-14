/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Random-turn selection games -/

@[expose] public section

namespace MathlibExt.GameTheory.RandomTurnSelection

open Finset

variable {α : Type*} [DecidableEq α]

/-- **Value of a fair random-turn selection game.** At a position with first-player holdings $H$
and remaining items $U$, an independent fair coin chooses which player claims one item of $U$.
The first player maximizes and the second minimizes the first player's final payoff $f(H)$.
The value at a nonterminal position is half the sum of the greatest first-player successor value
and the least second-player successor value; at a terminal position it is $f(H)$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §9.2, pp. 172–173, gives the terminal payoff and
equation (9.1) for legal positions under fair turns. This recursion records just
first-player holdings and remaining items; its definition on all pairs of finite sets, even
overlapping ones, is used here. -/
noncomputable def value (f : Finset α → ℝ) (H U : Finset α) : ℝ :=
  if h : U.Nonempty then
    (U.attach.sup' (by simpa using h) (fun s => value f (insert s.val H) (U.erase s.val)) +
      U.attach.inf' (by simpa using h) (fun s => value f H (U.erase s.val))) / 2
  else f H
termination_by U.card
decreasing_by all_goals exact card_erase_lt_of_mem (Subtype.prop _)

-- Average payoff over the uniformly random completions.
noncomputable def mean (f : Finset α → ℝ) (H U : Finset α) : ℝ :=
  (∑ T ∈ U.powerset, f (H ∪ T)) / 2 ^ U.card

private theorem mean_split (f : Finset α → ℝ) (H U : Finset α) {s : α} (hs : s ∈ U) :
    mean f (insert s H) (U.erase s) + mean f H (U.erase s) = 2 * mean f H U := by
  conv_rhs => rw [← insert_erase hs]
  simp only [mean, sum_powerset_insert (notMem_erase _ _), card_insert_of_notMem (notMem_erase _ _),
    pow_succ, union_insert, insert_union]
  ring

private theorem value_eq_mean (f : Finset α → ℝ) (H U : Finset α) : value f H U = mean f H U := by
  rw [value]
  split_ifs with h
  · let left (s : ↥U) := mean f (insert s.val H) (U.erase s.val)
    let right (s : ↥U) := mean f H (U.erase s.val)
    have hp (s : ↥U) : left s + right s = 2 * mean f H U := mean_split f H U s.property
    have eleft (s : ↥U) : value f (insert s.val H) (U.erase s.val) = left s :=
      value_eq_mean f _ _
    have eright (s : ↥U) : value f H (U.erase s.val) = right s := value_eq_mean f _ _
    simp_rw [eleft, eright]
    obtain ⟨m, hm, he⟩ := exists_mem_eq_sup' (s := U.attach) (by simpa using h) left
    have hmin : U.attach.inf' (by simpa using h) right = right m := by
      apply le_antisymm (inf'_le right hm)
      apply le_inf'
      intro i hi
      have hi' := le_sup' (s := U.attach) left hi
      rw [he] at hi'
      linarith [hp i, hp m]
    rw [he, hmin]
    linarith [hp m]
  · have := not_nonempty_iff_eq_empty.mp h
    subst U
    simp [mean]
termination_by U.card
decreasing_by all_goals exact card_erase_lt_of_mem (Subtype.prop _)

/-- **Random-turn selection value.** When a fair coin awards each pick of a finite board $S$ and
the first player receives $f(T)$ for their final holdings $T$, the value from the empty initial
holdings is the mean of $f$ over all $2^{|S|}$ subsets, including the empty subset.

Source: A. R. Karlin and Y. Peres, [*Game Theory,
Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December
13, 2016, Theorem 9.2.1. -/
theorem initial_value (f : Finset α → ℝ) (S : Finset α) :
    value f ∅ S = (∑ T ∈ S.powerset, f T) / 2 ^ S.card := by simp [value_eq_mean, mean]

-- In legal positions the two holdings need not be recorded separately: the second player's
-- holdings are the board minus H and U. A pure strategy chooses any remaining item, not a turn.
abbrev Strategy (S : Finset α) := ∀ (H U : Finset α), H ∪ U ⊆ S → Disjoint H U →
  U.Nonempty → ↥U

/-- **Both players have the same optimal pure strategies in random-turn selection.** A rule
selects one remaining item at every nonterminal position of a finite board. It always maximizes
the first player's continuation value on a first-player turn if and only if it always minimizes
that value on a second-player turn. All tied optima are included.

Source: A. R. Karlin and Y. Peres, [*Game Theory,
Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December
13, 2016, Theorem 9.2.1. -/
theorem optimal_iff (f : Finset α → ℝ) (S : Finset α) (σ : Strategy S) :
    (∀ H U hS hd hU, let s := (σ H U hS hd hU).val
      ∀ t ∈ U, value f (insert t H) (U.erase t) ≤ value f (insert s H) (U.erase s)) ↔
    (∀ H U hS hd hU, let s := (σ H U hS hd hU).val
      ∀ t ∈ U, value f H (U.erase s) ≤ value f H (U.erase t)) := by
  simp_rw [value_eq_mean]
  constructor <;> intro opt H U hS hd hU t ht <;>
    have h₁ := mean_split f H U ht <;> have h₂ := mean_split f H U (σ H U hS hd hU).property <;>
    have hopt := opt H U hS hd hU t ht <;> linarith

end MathlibExt.GameTheory.RandomTurnSelection
