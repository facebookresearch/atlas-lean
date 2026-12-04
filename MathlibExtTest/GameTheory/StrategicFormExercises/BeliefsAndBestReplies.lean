/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExtTest.GameTheory.StrategicFormExercises.MixedDominance
import MathlibExt.GameTheory.CorrelatedEquilibrium

/-!
# Week 4 exercises: beliefs and best replies

Clients of `MixedNashExistence.pureExpectedPayoff`, `StrategicGame.IsStrictlyDominatedByMixed`,
`NoRegretDynamics.IsDistribution` and `CorrelatedEquilibrium.productDist`.

This base has no reusable rationalizability declaration (never-best-reply versus mixed strict
dominance, or the greatest self-justifying family). The exercises below are instances only: the
two-player part uses the week-two game, and the three-player part is an elementary probability
witness about one player's beliefs, stated with the Atlas distribution and product-distribution
definitions. Replace it with the general provider once that declaration lands.

## Exercises

* `threshold_isBestReply_iff`: in the week-two game, B (utility `(c,c)`) is a best reply to the
  column mix with probability `p` on L exactly when `max (3p) (3 - 3p) ≤ c`.
* `threshold_exists_belief_iff`: B is a best reply to some belief exactly when `3/2 ≤ c`.
* `threshold_neverBestReply_iff_dominated`: the two-player instance of "never a best reply iff
  strictly dominated by a mixture" (Osborne and Rubinstein, Lemma 60.1).
* `corrBelief`, `corrBelief_isDistribution`, `corrBelief_ne_productDist`: a joint belief about
  two opponents that is not the product of any pair of independent beliefs.
* `three_isBestReply_corrBelief`, `three_not_isBestReply_productDist`: in a three-player
  example, an action is a best reply to the correlated belief but to no independent belief.
-/

namespace MathlibExtTest.GameTheory.StrategicFormExercises

open MathlibExt.GameTheory
open MathlibExt.GameTheory.StrategicGame
open MathlibExt.GameTheory.MixedNashExistence
open MathlibExt.GameTheory.NoRegretDynamics (IsDistribution)
open MathlibExt.GameTheory.CorrelatedEquilibrium (productDist)
open Convexity

theorem col_weights_one (y : StdSimplex ℝ (RowColAct 1)) : y.weights 1 = 1 - y.weights 0 := by
  have h := y.total_of_fintype
  change ∑ b : Fin 2, y.weights b = 1 at h
  rw [Fin.sum_univ_two] at h
  linarith

/-- **Classifying B by `max (3p) (3 - 3p)`.** Against the column mix with probability `p` on L,
T earns `3p`, M earns `3 - 3p` and B earns `c`. -/
theorem threshold_isBestReply_iff (c : ℝ) (σ : ∀ j, StdSimplex ℝ (RowColAct j)) :
    (∀ a : Fin 3, pureExpectedPayoff (thresholdGame c).payoff σ 0 a ≤
        pureExpectedPayoff (thresholdGame c).payoff σ 0 (2 : Fin 3)) ↔
      max (3 * (σ 1).weights 0) (3 - 3 * (σ 1).weights 0) ≤ c := by
  simp only [thresholdGame_pureExpectedPayoff, col_weights_one]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp [thresholdTable] at h0 h1
    exact max_le (by linarith) (by linarith)
  · intro h a
    have := le_max_left (3 * (σ 1).weights 0) (3 - 3 * (σ 1).weights 0)
    have := le_max_right (3 * (σ 1).weights 0) (3 - 3 * (σ 1).weights 0)
    fin_cases a <;> simp [thresholdTable] <;> linarith

/-- A mixed profile of the week-two game whose column part plays L with probability `1/2`. -/
noncomputable def halfColumnProfile : ∀ j, StdSimplex ℝ (RowColAct j) :=
  (piFinTwoEquiv fun j => StdSimplex ℝ (RowColAct j)).symm
    (StdSimplex.single (0 : Fin 3),
      StdSimplex.duple (0 : Fin 2) 1 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num))

theorem halfColumnProfile_weights : (halfColumnProfile 1).weights 0 = 1 / 2 := by
  simp [halfColumnProfile]

/-- B is a best reply to some belief about the column player exactly when `3/2 ≤ c`; the
minimum of `max (3p) (3 - 3p)` is `3/2`, at `p = 1/2`. -/
theorem threshold_exists_belief_iff (c : ℝ) :
    (∃ σ : ∀ j, StdSimplex ℝ (RowColAct j), ∀ a : Fin 3,
        pureExpectedPayoff (thresholdGame c).payoff σ 0 a ≤
          pureExpectedPayoff (thresholdGame c).payoff σ 0 (2 : Fin 3)) ↔ 3 / 2 ≤ c := by
  constructor
  · rintro ⟨σ, hσ⟩
    have h := (threshold_isBestReply_iff c σ).1 hσ
    have := le_max_left (3 * (σ 1).weights 0) (3 - 3 * (σ 1).weights 0)
    have := le_max_right (3 * (σ 1).weights 0) (3 - 3 * (σ 1).weights 0)
    linarith
  · intro hc
    refine ⟨halfColumnProfile, (threshold_isBestReply_iff c _).2 ?_⟩
    rw [halfColumnProfile_weights]
    norm_num
    linarith

/-- **Two-player instance of Lemma 60.1.** B is never a best reply to a belief about the column
player exactly when some mixture strictly dominates it. -/
theorem threshold_neverBestReply_iff_dominated (c : ℝ) :
    (¬ ∃ σ : ∀ j, StdSimplex ℝ (RowColAct j), ∀ a : Fin 3,
        pureExpectedPayoff (thresholdGame c).payoff σ 0 a ≤
          pureExpectedPayoff (thresholdGame c).payoff σ 0 (2 : Fin 3)) ↔
      ∃ q, (thresholdGame c).IsStrictlyDominatedByMixed 0 (2 : Fin 3) q := by
  rw [threshold_exists_belief_iff, exists_isStrictlyDominatedByMixed_iff, not_le]

/-! ### Three players: correlated versus independent beliefs

Player `0` chooses among A, B, C, D (`0, 1, 2, 3`). Its two opponents each choose `0` or `1`;
an opponent profile is `s : Fin 2 → Fin 2`. A pays `8` when both opponents play `0`, C pays `8`
when both play `1`, B pays `4` when the opponents match, and D pays `3` always. -/

/-- Player `0`'s utilities in the three-player example. -/
def threeTable (a : Fin 4) (s : Fin 2 → Fin 2) : ℝ :=
  ![if s 0 = 0 ∧ s 1 = 0 then 8 else 0, if s 0 = s 1 then 4 else 0,
    if s 0 = 1 ∧ s 1 = 1 then 8 else 0, 3] a

/-- Player `0`'s expected utility from `a` under a belief `μ` about the opponents' profile. -/
def beliefPayoff (μ : (Fin 2 → Fin 2) → ℝ) (a : Fin 4) : ℝ :=
  ∑ s, μ s * threeTable a s

/-- The correlated belief: the opponents play `(0,0)` or `(1,1)`, each with probability `1/2`. -/
noncomputable def corrBelief (s : Fin 2 → Fin 2) : ℝ := if s 0 = s 1 then 1 / 2 else 0

theorem corrBelief_isDistribution : IsDistribution corrBelief := by
  refine ⟨fun s => by unfold corrBelief; split_ifs <;> norm_num, ?_⟩
  rw [sum_fin_two_profiles]
  simp [corrBelief]
  norm_num

/-- The correlated belief has independent-looking marginals, but it is not a product of any
two beliefs about the individual opponents. -/
theorem corrBelief_ne_productDist (σ : Fin 2 → Fin 2 → ℝ) : corrBelief ≠ productDist σ := by
  intro h
  have h00 := congrFun h ![0, 0]
  have h11 := congrFun h ![1, 1]
  have h01 := congrFun h ![0, 1]
  simp [corrBelief, productDist, Fin.prod_univ_two] at h00 h11 h01
  rcases h01 with h01 | h01 <;> simp [h01] at h00 h11

/-- **B is a best reply to the correlated belief**: A, B and C earn `4` and D earns `3`. -/
theorem three_isBestReply_corrBelief (a : Fin 4) :
    beliefPayoff corrBelief a ≤ beliefPayoff corrBelief 1 := by
  fin_cases a <;>
    simp [beliefPayoff, sum_fin_two_profiles, corrBelief, threeTable] <;> norm_num

/-- **B is a best reply to no independent belief.** If the opponents independently play `0`
with probabilities `p` and `q`, B ties A and C only when `p q = (1-p)(1-q)`, which forces
`p + q = 1` and B's payoff `8 p (1-p) ≤ 2 < 3`, D's payoff. -/
theorem three_not_isBestReply_productDist (σ : Fin 2 → Fin 2 → ℝ) (h0 : ∀ i a, 0 ≤ σ i a)
    (h1 : ∀ i, ∑ a, σ i a = 1) :
    ∃ a, beliefPayoff (productDist σ) 1 < beliefPayoff (productDist σ) a := by
  by_contra hne
  push Not at hne
  have hA := hne 0
  have hC := hne 2
  have hD := hne 3
  have s0 := h1 0
  have s1 := h1 1
  rw [Fin.sum_univ_two] at s0 s1
  simp [beliefPayoff, sum_fin_two_profiles, productDist, Fin.prod_univ_two, threeTable] at hA hC hD
  set p := σ 0 0
  set q := σ 1 0
  have e0 : σ 0 1 = 1 - p := by linarith
  have e1 : σ 1 1 = 1 - q := by linarith
  rw [e0, e1] at hA hC hD
  have hp0 := h0 0 0
  have hp1 : p ≤ 1 := by linarith [h0 0 1]
  have hpq : p * q = (1 - p) * (1 - q) := by linarith
  have hq : q = 1 - p := by linarith
  rw [hq] at hD
  nlinarith [sq_nonneg (p - 1 / 2)]

end MathlibExtTest.GameTheory.StrategicFormExercises
