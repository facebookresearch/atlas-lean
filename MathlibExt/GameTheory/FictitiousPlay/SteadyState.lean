/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Absorption in two-player fictitious play

An initial assessment is specified by its distribution and a positive total count (not
necessarily integral). Scores use counts rather than frequencies: the common denominator at
round $t$ is the prior count plus $t$, so this does not change any best response.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FictitiousPlay

open Finset Convexity

variable {I J : Type*} [Fintype I] [Fintype J]

-- Score of action i against the prior counts and the first t actual observations.
noncomputable def score (u : I → J → ℝ) (p : StdSimplex ℝ J) (mass : ℝ)
    (obs : ℕ → J) (t : ℕ) (i : I) : ℝ :=
  mass * ∑ j, u i j * p.weights j + ∑ s ∈ range t, u i (obs s)

omit [Fintype I] in
theorem score_succ (u : I → J → ℝ) (p : StdSimplex ℝ J) (mass : ℝ)
    (obs : ℕ → J) (t : ℕ) (i : I) :
    score u p mass obs (t + 1) i = score u p mass obs t i + u i (obs t) := by
  simp [score, sum_range_succ, add_assoc]

/-- **Fictitious play in a finite two-player game.** Each player starts with a distribution on
the opponent's actions and a positive, real total prior count. In every round both choose pure
best replies to their own current assessments; ties may be resolved arbitrarily. A player's
assessment counts the initial weights together with one unit for each observed opponent action.
The two payoff matrices need not define a zero-sum game.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
authors’ revision 1.1 (2010), §7.2, pp. 206–207, describes best replies to normalized counts,
positive total prior counts, unit updates, and choices at ties. Here each prior is represented by a
distribution and a positive real mass; the score omits the common positive denominator. -/
structure Run (A B : I → J → ℝ) where
  row : ℕ → I
  col : ℕ → J
  priorRow : StdSimplex ℝ J
  priorCol : StdSimplex ℝ I
  massRow : ℝ
  massCol : ℝ
  massRow_pos : 0 < massRow
  massCol_pos : 0 < massCol
  row_best : ∀ t i, score A priorRow massRow col t i ≤ score A priorRow massRow col t (row t)
  col_best : ∀ t j, score (Function.swap B) priorCol massCol row t j ≤
    score (Function.swap B) priorCol massCol row t (col t)

/-- **Absorption in fictitious play.** A pure pair $(i,j)$ is absorbing when, in every run and
at every date at which the pair is played, it is played again at the next date. This condition
alone does not assert that the pair is ever played.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
authors’ revision 1.1 (2010), Definition 7.2.1, p. 208, defines a steady state by next-round
repetition after an occurrence. The predicate here quantifies that condition over the runs above. -/
def Absorbing (A B : I → J → ℝ) (i : I) (j : J) : Prop :=
  ∀ (s : Run A B) t, s.row t = i → s.col t = j → s.row (t + 1) = i ∧ s.col (t + 1) = j

/-- **A strict pure equilibrium is a steady state of fictitious play.** Consider a finite
two-player stage game. If every change of row at $(i,j)$ strictly hurts the row player and every
change of column strictly hurts the column player, then once $(i,j)$ is played it must recur
one round later, for every choice of initial assessments and tie-breaking rule.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
authors’ revision 1.1 (2010), Theorem 7.2.2, p. 208, gives absorption for a strict pure stage
equilibrium. The proof here works for every positive initial count mass and every selection
among tied best replies allowed by the two-player run definition. -/
theorem absorbing_of_strictNash {A B : I → J → ℝ} {i : I} {j : J}
    (hr : ∀ k ≠ i, A k j < A i j) (hc : ∀ l ≠ j, B i l < B i j) : Absorbing A B i j := by
  intro s t hi hj
  constructor
  · by_contra hn
    have old := s.row_best t (s.row (t + 1))
    have new := s.row_best (t + 1) i
    rw [hi] at old
    simp only [score_succ, hj] at new
    linarith [hr _ hn]
  · by_contra hn
    have old := s.col_best t (s.col (t + 1))
    have new := s.col_best (t + 1) j
    rw [hj] at old
    simp only [score_succ, hi, Function.swap] at new
    linarith [hc _ hn]

end MathlibExt.GameTheory.FictitiousPlay
