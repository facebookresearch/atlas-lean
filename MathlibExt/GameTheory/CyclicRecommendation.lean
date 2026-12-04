/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.CorrelatedEquilibrium

/-! # A coarse correlated equilibrium that is not correlated

The column player is indifferent. Against column `j`, the row player earns one for matching
and two for playing `j + 1` modulo three. A uniform diagonal recommendation is as good as
every fixed action but not as good as shifting each recommendation by one. The pair incentive
has unconditioned gain `1 / 3`, whereas the entire cyclic remapping has gain `1`.

The deviations are those of Roughgarden, CS364A (2013), Lecture 17, Proposition 3.1, and
Blum and Mansour, *Algorithmic Game Theory* (2007), Chapter 4, Definition 4.11.
-/

@[expose] public section

namespace MathlibExt.GameTheory.CyclicRecommendation

open Finset
open MathlibExt.GameTheory.NoRegretDynamics
open MathlibExt.GameTheory.CorrelatedEquilibrium

/-- The row payoff against a column: one for matching, two for playing one ahead. -/
def rowPayoff (r c : Fin 3) : ℝ := if r = c then 1 else if r = c + 1 then 2 else 0

/-- Costs for the two players: the row player minimizes the negative payoff, the column
player has cost zero at every profile. -/
def gameCost (i : Fin 2) (s : Fin 2 → Fin 3) : ℝ :=
  if i = 0 then -rowPayoff (s 0) (s 1) else 0

/-- Three equally likely rounds in which the two recommendations coincide. -/
def diagonalPlay (t : Fin 3) : Fin 2 → Fin 3 := fun _ => t

/-- The uniform diagonal distribution, written using the native empirical law. -/
noncomputable def diagonalLaw : (Fin 2 → Fin 3) → ℝ := empirical diagonalPlay

/-- The expectation of any observable under the diagonal law is the mean of three values. -/
theorem diagonalLaw_expectation (f : (Fin 2 → Fin 3) → ℝ) :
    ∑ s, diagonalLaw s * f s =
      (f (diagonalPlay 0) + f (diagonalPlay 1) + f (diagonalPlay 2)) / 3 := by
  rw [diagonalLaw, sum_empirical_mul, Fin.sum_univ_three]
  norm_num

/-- Following the recommendation gives expected row payoff one. -/
theorem expected_follow : ∑ s, diagonalLaw s * rowPayoff (s 0) (s 1) = 1 := by
  rw [diagonalLaw_expectation]
  norm_num [diagonalPlay, rowPayoff]

/-- Every fixed row action has expected payoff one against the uniform column. -/
theorem expected_fixed (a : Fin 3) : ∑ s, diagonalLaw s * rowPayoff a (s 1) = 1 := by
  rw [diagonalLaw_expectation]
  fin_cases a <;> norm_num [diagonalPlay, rowPayoff, Fin.reduceFinMk, Fin.isValue]

/-- Shifting every recommendation one place forward gives expected payoff two. -/
theorem expected_shift : ∑ s, diagonalLaw s * rowPayoff (s 0 + 1) (s 1) = 2 := by
  rw [diagonalLaw_expectation]
  norm_num [diagonalPlay, rowPayoff, Fin.reduceFinMk, Fin.isValue]

/-- The cyclic remapping gains one in expectation, relative to following. -/
theorem cyclic_gain : (∑ s, diagonalLaw s * rowPayoff (s 0 + 1) (s 1)) -
    (∑ s, diagonalLaw s * rowPayoff (s 0) (s 1)) = 1 := by
  rw [expected_shift, expected_follow]
  norm_num

/-- The cyclic remapping is optimal among all recommendation-dependent row deviations. -/
theorem cyclic_max_gain : IsGreatest
    (Set.range fun φ : Fin 3 → Fin 3 =>
      (∑ s, diagonalLaw s * rowPayoff (φ (s 0)) (s 1)) -
        ∑ s, diagonalLaw s * rowPayoff (s 0) (s 1)) 1 := by
  refine ⟨⟨(· + 1), cyclic_gain⟩, ?_⟩
  rintro _ ⟨φ, rfl⟩
  have bound (r c : Fin 3) : rowPayoff r c ≤ 2 := by
    unfold rowPayoff
    split_ifs <;> norm_num
  change (∑ s, diagonalLaw s * rowPayoff (φ (s 0)) (s 1)) - _ ≤ 1
  rw [expected_follow, diagonalLaw_expectation]
  dsimp [diagonalPlay]
  linarith [bound (φ 0) 0, bound (φ 1) 1, bound (φ 2) 2]

/-- Following is optimal against every fixed unilateral deviation of either player. -/
theorem isCoarseCorrelatedEq_diagonalLaw : IsCoarseCorrelatedEq gameCost diagonalLaw 0 := by
  refine ⟨isDistribution_empirical diagonalPlay, fun i a => ?_⟩
  fin_cases i
  · simpa [gameCost, Function.update, mul_neg, sum_neg_distrib] using
      le_of_eq ((expected_fixed a).trans expected_follow.symm)
  · simp [gameCost]

/-- Changing just one row recommendation to its successor has unconditioned gain one third. -/
theorem expected_single_switch (a : Fin 3) :
    ∑ s, diagonalLaw s * switchGain gameCost 0 a (a + 1) s = 1 / 3 := by
  rw [diagonalLaw_expectation]
  fin_cases a <;> norm_num [diagonalPlay, switchGain, gameCost, Function.update, rowPayoff,
    Fin.reduceFinMk, Fin.isValue]

/-- The diagonal distribution is not correlated: a single row incentive is violated. -/
theorem not_isCorrelatedEq_diagonalLaw : ¬ IsCorrelatedEq gameCost diagonalLaw 0 := by
  intro h
  have hle := h.2 0 0 (0 + 1)
  rw [expected_single_switch] at hle
  norm_num at hle

end MathlibExt.GameTheory.CyclicRecommendation
