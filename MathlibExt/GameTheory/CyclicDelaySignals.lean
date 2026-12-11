/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Obedience in a cyclic contest with costly ties -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CyclicDelaySignals

open Finset

/-- **Payoff in the cyclic three-action contest.** Actions are numbered modulo three. Winning
pays one, losing pays zero, and equal actions cost each player the specified real penalty.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 7.4, p. 147, uses the penalty one.
The extension to a variable tie cost is defined here. -/
def gain (d : ℝ) (i j : Fin 3) : ℝ :=
  if i=j then -d else if i=j + 1 then 1 else 0

/-- **Cyclic signal probabilities.** Divide each of the real orbit masses for ties, row wins
and column wins equally among its three ordered action pairs. This gives a probability law
when the masses are nonnegative and their sum is one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 7.4, p. 147, displays one balanced
no-tie law. The full orbit-mass parametrization is defined here. -/
def law (s w l : ℝ) (i j : Fin 3) : ℝ :=
  (if i=j then s else if i=j + 1 then w else l) / 3

/-- **Obedience of a cyclic recommendation.** In a three-action game numbered modulo three,
an action beats its predecessor for payoff one; a loss pays zero and a tie pays $-d$.
The device assigns total probabilities $s,w,l$ to ties, row wins and column wins, uniformly
within each orbit. Obedience compares each recommended action to each fixed replacement
for either player, without dividing by the probability of the signal.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 7.4, p. 147, asks about a specific device
for tie penalty one. The three-parameter cyclic family and general penalty are defined here. -/
def Obedient (d s w l : ℝ) : Prop :=
  (∀ i k, 0 ≤ ∑ j, law s w l i j * (gain d i j - gain d k j)) ∧
  (∀ j k, 0 ≤ ∑ i, law s w l i j * (gain d j i - gain d k i))

/-- **Obedience polygon.** For a rotation-invariant device with tie mass $s$, row-win mass
$w$ and column-win mass $l$, let $d$ be the tie cost. Its obedience constraints reduce to
four tests. Against a one-step change in either direction the incentive depends only on
which player is recommended the action, not its label. The algebraic equivalence does not
require normalization; to get probabilities take nonnegative masses summing to one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 7.4, p. 147, asks whether the symmetric
no-tie device is a correlated equilibrium at $d=1$. The complete region is derived here. -/
theorem region (d s w l : ℝ) : Obedient d s w l ↔
    (1 + d) * s ≤ w + d * l ∧ l + d * s ≤ (1 + d) * w ∧
    (1 + d) * s ≤ l + d * w ∧ w + d * s ≤ (1 + d) * l := by
  constructor
  · rintro ⟨a, b⟩; have h1 := a 0 1; have h2 := a 0 2
    have h3 := b 0 1; have h4 := b 0 2
    norm_num [Fin.sum_univ_three, law, gain] at h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c, e⟩; constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_three, law, gain] <;> linarith

/-- **Maximum tie probability.** For a positive tie cost and probability masses summing
to one, a cyclic correlated equilibrium has tie probability at most $1/3$. Equality forces
both win probabilities to be $1/3$ as well, and these masses satisfy obedience. The upper
bound thus concerns recommendations, not just independently randomized Nash play.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 7.4, p. 147, poses the unit-cost instance.
This extremal tie probability and its equality criterion for every positive cost are proved here. -/
theorem tie_bound (d s w l : ℝ) (hd : 0 < d) (h : Obedient d s w l)
    (mass : s + w + l = 1) : s ≤ 1 / 3 ∧ (s = 1 / 3 ↔ w = 1 / 3 ∧ l = 1 / 3) ∧
      Obedient d (1 / 3) (1 / 3) (1 / 3) := by
  obtain ⟨A, B, C, D⟩ := (region ..).1 h
  have le : s ≤ 1 / 3 := by
    by_contra! bad; nlinarith only [A, C, mass,
      mul_pos (by linarith : 0 < 1 + d) (by linarith : 0 < 3 * s - 1),
      congrArg (fun z : ℝ => d * z) mass]
  refine ⟨le,⟨?_, ?_⟩, (region ..).2 (by refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)⟩
  · intro hs; have sum : w + l=2 / 3 := by linarith
    have hmul := congrArg (fun z : ℝ => d * z) sum
    have smul := congrArg (fun z : ℝ => d * z) hs
    have pair : w=l := by
      rcases lt_trichotomy w l with lt | eq | lt
      · nlinarith only [B, sum, hmul, smul, mul_pos hd (sub_pos.mpr lt), lt]
      · exact eq
      · nlinarith only [D, sum, hmul, smul, mul_pos hd (sub_pos.mpr lt), lt]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨a, b⟩; linarith

/-- **Efficient payoff divisions.** With tie cost $d>0$ and no ties, let $w$ be the row
player's win probability, so column wins with probability $1-w$. The device is obedient
exactly for $1/(2+d)≤w≤(1+d)/(2+d)$. These win probabilities are also the players' expected
payoffs, because a win pays one and a loss zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 7.4, p. 147, asks about the balanced
no-tie recommendation at unit cost. All attainable asymmetric splits are identified here. -/
theorem efficient (d w : ℝ) (hd : 0 < d) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    Obedient d 0 w (1 - w) ↔ w ∈ Set.Icc (1 / (2 + d)) ((1 + d) / (2 + d)) := by
  have den : 0 < 2 + d := by linarith
  rw [region, Set.mem_Icc, div_le_iff₀ den, le_div_iff₀ den]; constructor
  · rintro ⟨_, a, _, b⟩; constructor <;> linarith
  · rintro ⟨a, b⟩; refine ⟨?_, by linarith, ?_, by linarith⟩
    · nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hw.2), hw.1]
    · nlinarith [mul_nonneg hd.le hw.1, hw.2]

end MathlibExt.GameTheory.CyclicDelaySignals
