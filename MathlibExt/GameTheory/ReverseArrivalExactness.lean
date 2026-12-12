/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Marginal credits averaged with reverse arrival order -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ReverseArrivalExactness

open Finset

/-- **Credit in a reversed pair of arrival orders.** In a transferable-utility game on
a finite player set $N$, let $v(S)$ be the worth of coalition $S$. Before player $i$
arrives, suppose $S$ has arrived and $i$ does not belong to $S$. In the reverse order the
predecessors are $N\setminus(S\cup\{i\})$. Give $i$ the arithmetic mean of its two
marginal contributions. Empty-coalition worth need not be zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5, p. 208, averages marginal
contributions over arrival orders. The paired credit is defined here. -/
def credit {I : Type*} [Fintype I] [DecidableEq I] (v : Finset I → ℝ) (i : I) (S : Finset I) :=
  (v (insert i S) - v S + v Sᶜ - v ((insert i S)ᶜ)) / 2

/-- **Exactness for every reversed pair.** Fix proposed credits $a_i$ in a finite game.
Every arrival order paired with its reversal gives these credits exactly when the function
$S\mapsto v(S)-v(N\setminus S)$ equals its value at the empty set plus $2\sum_{i\in S}a_i$.
Thus the part of the worth unchanged by complementation need not be additive. When the test
holds, each $a_i$ is half the sum of the player's first-entry and last-entry contributions,
and the credits sum to $v(N)-v(\varnothing)$. For each $i$, every subset not containing
$i$ is a possible predecessor set in a full arrival order.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5, p. 208, gives the random-arrival
formula for the Shapley value. The reverse-pair exactness criterion is proved here. -/
theorem criterion {I : Type*} [Fintype I] [DecidableEq I] (v : Finset I → ℝ) (a : I → ℝ) :
    let flat := ∀ i S, i ∉ S → credit v i S=a i
    let D := fun S : Finset I => v S - v Sᶜ
    (flat ↔ ∀ S, D S=D ∅+2*∑ i ∈ S, a i) ∧
      (flat → (∀ i, 2 * a i=v {i}-v ∅+v univ - v (univ.erase i)) ∧
        (∑ i, a i) = v univ - v ∅) := by
  intro flat D
  have diff (i S) : 2 * credit v i S=D (insert i S) - D S := by dsimp [credit, D]; ring
  have forward (h : flat) (S : Finset I) : D S=D ∅+2*∑ i ∈ S, a i := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [sum_insert hi]; linarith [diff i S, h i S hi]
  refine ⟨⟨forward, ?_⟩, ?_⟩
  · intro h i S hi; have e := h (insert i S); rw [sum_insert hi] at e
    linarith [diff i S, h S]
  · intro h; constructor
    · intro i; have e := h i ∅ (notMem_empty _)
      dsimp [credit] at e; simp only [compl_empty, compl_singleton] at e
      linarith
    · have eq := forward h univ; simp only [D, compl_univ, compl_empty] at eq; linarith

end MathlibExt.GameTheory.ReverseArrivalExactness
