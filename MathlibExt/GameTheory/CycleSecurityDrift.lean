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

/-! # Approximate security on a directed cycle -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CycleSecurityDrift

open Finset

/-- **Row security at level minus epsilon on a directed cycle.** Vertices are numbered zero
through $m$, cyclically. Row gains one for choosing the predecessor of column and loses one
when matching column, with the algebraic gains canceling on a one-vertex cycle. A probability
table $p$ has nonnegative entries and unit total on these vertices. Its payoff against column
$j$ is predecessor mass minus $p_j$. Thus the forward rise at every edge is at most $ε$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.17, p. 53, gives generalized matching
pennies and asks about the value and an equalizer. Approximate cycle security is defined here. -/
def Safe (m : ℕ) (ε : ℝ) (p : ℕ → ℝ) :=
  (∀ i ≤ m, 0 ≤ p i) ∧ (∑ i ∈ range (m + 1), p i)=1 ∧ p 0 - p m ≤ ε ∧
    ∀ i < m, p (i + 1) - p i ≤ ε

private theorem index_sum (m : ℕ) :
    (∑ i ∈ range (m + 1), (i : ℝ)) = ((m : ℝ) + 1) * m / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

/-- **Sharp coordinate drift from uniform play.** In the unit cycle on $m+1$ vertices with
row security at least $-ε$, the last vertex's mass is at most $1/(m+1)+mε/2$ and the first
vertex's mass is at least $1/(m+1)-mε/2$. The labelling can start immediately after any chosen
vertex to give its upper bound or at the chosen vertex to give its lower bound. For $ε=0$
this forces uniform play. Nonnegativity may give a tighter bound when the tolerance is large.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.17, p. 53, asks for a zero-value
strategy for a general weighted digraph. The quantitative cycle estimates are proved here. -/
theorem drift (m : ℕ) (ε : ℝ) (p : ℕ → ℝ) (safe : Safe m ε p) :
    p m ≤ 1 / ((m : ℝ) + 1) + m * ε / 2 ∧ 1 / ((m : ℝ) + 1) - m * ε / 2 ≤ p 0 := by
  have chain (i j : ℕ) (le : i ≤ j) (endp : j ≤ m) :
      p j - p i ≤ ((j : ℝ) - i) * ε := by
    induction j, le using Nat.le_induction with
    | base => simp
    | succ j ij ih =>
      have h := safe.2.2.2 j (by omega); have b := ih (by omega); push_cast; linarith
  have last := sum_le_sum (s := range (m + 1)) (fun i hi => chain i m (by simpa using hi) le_rfl)
  have first := sum_le_sum (s := range (m + 1))
    (fun i hi => chain 0 i (Nat.zero_le _) (by simpa using hi))
  rw [sum_sub_distrib,← sum_mul, sum_sub_distrib, index_sum, safe.2.1] at last
  rw [sum_sub_distrib,← sum_mul, sum_sub_distrib, index_sum, safe.2.1] at first
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero, mul_zero,
    sub_zero] at last first
  have den : 0 < (m : ℝ) + 1 := by positivity
  constructor
  · apply (le_of_sub_nonpos ?_); field_simp; nlinarith
  · apply (le_of_sub_nonpos ?_); field_simp; nlinarith

/-- **The extremal linear ramp.** For $m+1$ cycle vertices and $ε≥0$ such that
$mε/2≤1/(m+1)$, the probabilities $1/(m+1)+(i-m/2)ε$ give security at least $-ε$, and
attain both coordinate bounds at once. Hence the coefficient $m/2$ cannot be reduced in the
small-error regime. The wraparound edge drops rather than rises.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.17, p. 53, poses an exact equalizer
problem. The small-tolerance extremizing distribution and equality cases are constructed here. -/
theorem sharp (m : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (small : (m : ℝ) * ε / 2 ≤ 1 / ((m : ℝ) + 1)) :
    ∃ p, Safe m ε p ∧ p m = 1 / ((m : ℝ) + 1) + m * ε / 2 ∧
      p 0 = 1 / ((m : ℝ) + 1) - m * ε / 2 := by
  let p := fun i : ℕ => 1 / ((m : ℝ) + 1) + ((i : ℝ) - (m : ℝ) / 2) * ε
  have den : (m : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨p,⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i _; dsimp [p]; nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hε]
  · dsimp [p]; rw [sum_add_distrib,← sum_mul, sum_sub_distrib, index_sum]
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; field_simp; ring
  · dsimp [p]; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hε]
  · intro i _; dsimp [p]; push_cast; linarith
  · dsimp [p]; ring
  · dsimp [p]; push_cast; ring

end MathlibExt.GameTheory.CycleSecurityDrift
