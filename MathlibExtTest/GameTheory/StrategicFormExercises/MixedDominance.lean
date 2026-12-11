/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExtTest.GameTheory.StrategicFormExercises.PayoffTables
import MathlibExt.GameTheory.MixedStrategyDominance
import MathlibExt.GameTheory.MixedNashSupport
import Mathlib.Tactic.Linarith

/-!
# Week 2 exercises: strict versus weak, pure versus mixed dominance

Clients of `StrategicGame.IsStrictlyDominatedByMixed`, `StrategicGame.IsWeaklyDominatedByMixed`,
`DominantStrategy.IsStrictlyDominant.isStrictlyDominatedByMixed_single`,
`MixedNashExistence.pureExpectedPayoff` and
`MixedNashExistence.isMixedNash_iff_forall_pureExpectedPayoff_le`.

The row player has three actions T, M, B (`0, 1, 2`) and the column player two, L and R
(`0, 1`). The row player's utilities are `(3,0)`, `(0,3)` and `(c,c)`; the column player's
utility is `0` throughout. Costs are negated utilities, as in the Atlas definitions.

## Exercises

* `thresholdGame_rowCost_sum`: the expected cost of a row mixture against a pure column.
* `thresholdGame_pureExpectedPayoff`: a row action's expected utility against a column mix.
* `half_isStrictlyDominatedByMixed_iff`: the half-half mixture of T and M strictly dominates B
  exactly when `c < 3/2`.
* `exists_isStrictlyDominatedByMixed_iff`: some mixture strictly dominates B exactly when
  `c < 3/2`.
* `not_isStrictlyDominatedByMixed_single`: for `c > 0` no pure action strictly dominates B.
* `threshold_not_isStrictlyDominatedByMixed`, `threshold_not_isWeaklyDominatedByMixed_half`,
  `threshold_isBestReply`: at `c = 3/2`, B survives and is a best reply to the half-half column
  mix.
* `pd_defect_strictlyDominates_cooperate`: a strictly dominant action, as a point mass,
  strictly dominates the alternative.
* `weakGame_isWeaklyDominatedByMixed`, `weakGame_isMixedNash`: a weakly dominated action can
  carry positive probability in a mixed Nash equilibrium.
-/

namespace MathlibExtTest.GameTheory.StrategicFormExercises

open MathlibExt.GameTheory
open MathlibExt.GameTheory.StrategicGame
open MathlibExt.GameTheory.MixedNashExistence
open Convexity

/-- Action types of a three-by-two game: three rows for player `0`, two columns for player `1`. -/
abbrev RowColAct (i : Fin 2) : Type := Fin (3 - i.val)

instance : NeZero (3 - (0 : Fin 2).val) := ⟨by decide⟩

instance : NeZero (3 - (1 : Fin 2).val) := ⟨by decide⟩

/-- Every column is L or R. -/
theorem col_cases (b : RowColAct 1) : b = 0 ∨ b = 1 := by
  change Fin 2 at b
  fin_cases b <;> simp

/-- The pure profile with row `a` and column `b`. -/
def rc (a : Fin 3) (b : Fin 2) : ∀ j, RowColAct j := (piFinTwoEquiv RowColAct).symm (a, b)

@[simp] theorem rc_zero (a : Fin 3) (b : Fin 2) : rc a b 0 = a := rfl

@[simp] theorem rc_one (a : Fin 3) (b : Fin 2) : rc a b 1 = b := rfl

/-- A sum over the six pure profiles of a three-by-two game. -/
theorem sum_rowCol (f : (∀ j, RowColAct j) → ℝ) :
    ∑ s, f s = ∑ a : Fin 3, ∑ b : Fin 2, f (rc a b) := by
  rw [← (piFinTwoEquiv RowColAct).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- The row player's utilities `(3,0)`, `(0,3)` and `(c,c)`. -/
def thresholdTable (c : ℝ) : Fin 3 → Fin 2 → ℝ := ![![3, 0], ![0, 3], ![c, c]]

/-- The three-by-two game with row utilities `A`; the column player's utility is `0`. -/
def rowTableGame (A : Fin 3 → Fin 2 → ℝ) : StrategicGame (Fin 2) RowColAct where
  payoff i σ := if i = 0 then A (σ 0) (σ 1) else 0
  strategy_nonempty i := ⟨⟨0, by fin_cases i <;> decide⟩⟩

/-- The three-by-two game in which only the row player's utility varies. -/
def thresholdGame (c : ℝ) : StrategicGame (Fin 2) RowColAct := rowTableGame (thresholdTable c)

/-- The half-half mixture of T and M. -/
noncomputable def halfTM : StdSimplex ℝ (RowColAct 0) :=
  StdSimplex.duple (0 : Fin 3) 1 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)

theorem halfTM_weights :
    halfTM.weights 0 = 1 / 2 ∧ halfTM.weights 1 = 1 / 2 ∧ halfTM.weights 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [halfTM]

theorem weights_sum_three (q : StdSimplex ℝ (RowColAct 0)) :
    q.weights 0 + q.weights 1 + q.weights 2 = 1 := by
  have h := q.total_of_fintype
  change ∑ b : Fin 3, q.weights b = 1 at h
  rw [Fin.sum_univ_three] at h
  exact h

/-- Expected cost of the row mixture `q` against the pure column `σ 1`. -/
theorem thresholdGame_rowCost_sum (c : ℝ) (q : StdSimplex ℝ (RowColAct 0)) (σ : ∀ j, RowColAct j) :
    (∑ b : RowColAct 0, q.weights b * (-(thresholdGame c).payoff 0 (Function.update σ 0 b))) =
      -(q.weights 0 * thresholdTable c 0 (σ 1) + q.weights 1 * thresholdTable c 1 (σ 1) +
        q.weights 2 * thresholdTable c 2 (σ 1)) := by
  change (∑ b : Fin 3, _) = _
  simp [Fin.sum_univ_three, thresholdGame, rowTableGame, Function.update]

/-- Expected utility of the row action `a` when the column player mixes with `σ 1`. -/
theorem rowTableGame_pureExpectedPayoff (A : Fin 3 → Fin 2 → ℝ)
    (σ : ∀ j, StdSimplex ℝ (RowColAct j)) (a : Fin 3) :
    pureExpectedPayoff (rowTableGame A).payoff σ 0 a =
      (σ 1).weights 0 * A a 0 + (σ 1).weights 1 * A a 1 := by
  simp only [pureExpectedPayoff, expectedPayoff, sum_rowCol, Fin.prod_univ_two]
  fin_cases a <;>
    simp [Fin.sum_univ_two, rowTableGame, StdSimplex.weights_single, Finsupp.single_apply,
      Function.update]

/-- The column player's expected utility in a row-table game is `0`. -/
theorem rowTableGame_expectedPayoff_one (A : Fin 3 → Fin 2 → ℝ)
    (σ : ∀ j, StdSimplex ℝ (RowColAct j)) : expectedPayoff (rowTableGame A).payoff σ 1 = 0 := by
  simp [expectedPayoff, rowTableGame]

/-- Expected utility of the row action `a` in the threshold game. -/
theorem thresholdGame_pureExpectedPayoff (c : ℝ) (σ : ∀ j, StdSimplex ℝ (RowColAct j))
    (a : Fin 3) :
    pureExpectedPayoff (thresholdGame c).payoff σ 0 a =
      (σ 1).weights 0 * thresholdTable c a 0 + (σ 1).weights 1 * thresholdTable c a 1 :=
  rowTableGame_pureExpectedPayoff _ σ a

/-- **Threshold.** The half-half mixture of T and M strictly dominates B exactly when
`c < 3/2`: against either column it earns `3/2`. -/
theorem half_isStrictlyDominatedByMixed_iff (c : ℝ) :
    (thresholdGame c).IsStrictlyDominatedByMixed 0 (2 : Fin 3) halfTM ↔ c < 3 / 2 := by
  obtain ⟨h0, h1, h2⟩ := halfTM_weights
  constructor
  · intro h
    have := h (rc 0 0) (by simp)
    rw [thresholdGame_rowCost_sum, h0, h1, h2] at this
    simp [thresholdGame, rowTableGame, thresholdTable, Function.update] at this
    linarith
  · intro hc σ _
    rw [thresholdGame_rowCost_sum, h0, h1, h2]
    rcases col_cases (σ 1) with hb | hb <;>
      simp [thresholdGame, rowTableGame, thresholdTable, Function.update, hb] <;> linarith

/-- **Some mixture dominates B iff `c < 3/2`.** Summing the two column inequalities of any
dominating mixture `q` gives `3 (1 - q B) > 2 c (1 - q B)`. -/
theorem exists_isStrictlyDominatedByMixed_iff (c : ℝ) :
    (∃ q, (thresholdGame c).IsStrictlyDominatedByMixed 0 (2 : Fin 3) q) ↔ c < 3 / 2 := by
  constructor
  · rintro ⟨q, hq⟩
    have hL := hq (rc 0 0) (by simp)
    have hR := hq (rc 0 1) (by simp)
    rw [thresholdGame_rowCost_sum] at hL hR
    simp [thresholdGame, rowTableGame, thresholdTable, Function.update] at hL hR
    have hs := weights_sum_three q
    have n0 := q.weights_nonneg 0
    have n1 := q.weights_nonneg 1
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (add_nonneg n0 n1)]
  · intro hc
    exact ⟨halfTM, (half_isStrictlyDominatedByMixed_iff c).2 hc⟩

/-- **No pure strict dominator.** For `c > 0`, no point mass strictly dominates B: T loses to B
against R, M loses to B against L, and B does not strictly beat itself. -/
theorem not_isStrictlyDominatedByMixed_single (c : ℝ) (hc : 0 < c) (b : RowColAct 0) :
    ¬ (thresholdGame c).IsStrictlyDominatedByMixed 0 (2 : Fin 3) (StdSimplex.single b) := by
  intro h
  have hL := h (rc 0 0) (by simp)
  have hR := h (rc 0 1) (by simp)
  rw [thresholdGame_rowCost_sum] at hL hR
  change Fin 3 at b
  fin_cases b <;>
    simp [thresholdGame, rowTableGame, thresholdTable, Function.update,
      StdSimplex.weights_single] at hL hR <;> linarith

/-- **At the threshold B survives.** At `c = 3/2` no mixture strictly dominates B. -/
theorem threshold_not_isStrictlyDominatedByMixed (q : StdSimplex ℝ (RowColAct 0)) :
    ¬ (thresholdGame (3 / 2)).IsStrictlyDominatedByMixed 0 (2 : Fin 3) q := fun h =>
  lt_irrefl (3 / 2 : ℝ) ((exists_isStrictlyDominatedByMixed_iff (3 / 2)).1 ⟨q, h⟩)

/-- At `c = 3/2` the half-half mixture ties B against both columns, so it does not even weakly
dominate B: weak domination needs strict improvement somewhere. -/
theorem threshold_not_isWeaklyDominatedByMixed_half :
    ¬ (thresholdGame (3 / 2)).IsWeaklyDominatedByMixed 0 (2 : Fin 3) halfTM := by
  rintro ⟨-, σ, -, hlt⟩
  obtain ⟨h0, h1, h2⟩ := halfTM_weights
  rw [thresholdGame_rowCost_sum, h0, h1, h2] at hlt
  rcases col_cases (σ 1) with hb | hb <;>
    simp [thresholdGame, rowTableGame, thresholdTable, Function.update, hb] at hlt <;> linarith

/-- At `c = 3/2`, B is a best reply when the column player mixes half-half: every row action
earns `3/2`. -/
theorem threshold_isBestReply (σ : ∀ j, StdSimplex ℝ (RowColAct j))
    (hσ : (σ 1).weights 0 = 1 / 2 ∧ (σ 1).weights 1 = 1 / 2) (a : Fin 3) :
    pureExpectedPayoff (thresholdGame (3 / 2)).payoff σ 0 a ≤
      pureExpectedPayoff (thresholdGame (3 / 2)).payoff σ 0 (2 : Fin 3) := by
  rw [thresholdGame_pureExpectedPayoff, thresholdGame_pureExpectedPayoff, hσ.1, hσ.2]
  fin_cases a <;> simp [thresholdTable] <;> norm_num

/-- In the prisoner's dilemma, defection is strictly dominant. -/
theorem pd_isStrictlyDominant_defect (i : Fin 2) :
    letI := prisonersDilemma.strategy_nonempty
    DominantStrategy.IsStrictlyDominant prisonersDilemma.payoff i 1 := by
  intro τ t ht
  have ht0 : t = 0 := by fin_cases t <;> simp_all
  subst ht0
  rw [profile_eq τ]
  generalize τ 0 = a
  generalize τ 1 = b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [prisonersDilemma, pdTable, Function.update]

/-- A strictly dominant action, as a point mass, strictly dominates the alternative. -/
theorem pd_defect_strictlyDominates_cooperate (i : Fin 2) :
    prisonersDilemma.IsStrictlyDominatedByMixed i 0 (StdSimplex.single 1) :=
  DominantStrategy.IsStrictlyDominant.isStrictlyDominatedByMixed_single
    (pd_isStrictlyDominant_defect i) (by decide)

/-- A two-by-two game in which the row player's T pays `(1,1)` and B pays `(1,0)` against L
and R; the column player's utility is `0`. -/
def weakGame : StrategicGame (Fin 2) (fun _ => Fin 2) where
  payoff i σ := if i = 0 then (if σ 0 = 1 ∧ σ 1 = 1 then 0 else 1) else 0
  strategy_nonempty _ := inferInstance

/-- T weakly dominates B: equal against L, strictly better against R. -/
theorem weakGame_isWeaklyDominatedByMixed :
    weakGame.IsWeaklyDominatedByMixed 0 1 (StdSimplex.single 0) := by
  refine ⟨fun σ _ => ?_, ⟨![1, 1], by simp, ?_⟩⟩
  · rw [Fin.sum_univ_two]
    by_cases h : σ 1 = 1 <;> simp [weakGame, StdSimplex.weights_single, Function.update, h]
  · rw [Fin.sum_univ_two]
    simp [weakGame, StdSimplex.weights_single, Function.update]

/-- A sum over the four pure profiles of a two-by-two game. -/
theorem sum_fin_two_profiles (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ s, f s = f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, piFinTwoEquiv_symm_apply]
  rfl

/-- The profile in which the row player mixes half-half and the column player plays L. -/
noncomputable def weakProfile : Fin 2 → StdSimplex ℝ (Fin 2) :=
  ![StdSimplex.duple 0 1 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num),
    StdSimplex.single 0]

/-- **Weakly dominated, yet played.** The weakly dominated B has probability `1/2` in a mixed
Nash equilibrium: against L the two rows tie. -/
theorem weakGame_isMixedNash :
    IsMixedNash weakGame.payoff weakProfile ∧ (weakProfile 0).weights 1 = 1 / 2 := by
  refine ⟨?_, by simp [weakProfile]⟩
  rw [isMixedNash_iff_forall_pureExpectedPayoff_le]
  intro i a
  fin_cases i <;> fin_cases a <;>
    simp [pureExpectedPayoff, expectedPayoff, sum_fin_two_profiles, Fin.prod_univ_two,
      weakProfile, weakGame, StdSimplex.weights_single, Finsupp.single_apply,
      Function.update] <;> norm_num

end MathlibExtTest.GameTheory.StrategicFormExercises
