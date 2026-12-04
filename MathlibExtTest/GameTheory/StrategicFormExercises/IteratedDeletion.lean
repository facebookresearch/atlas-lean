/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExtTest.GameTheory.StrategicFormExercises.MixedDominance
import MathlibExt.GameTheory.IteratedWeakDominance

/-!
# Week 3 exercises: iterated deletion

Clients of `MathlibExt.GameTheory.WeakDominanceStep`,
`MathlibExt.GameTheory.not_weakDominanceStep_of_constant`,
`MathlibExt.GameTheory.iteratedWeakDominance_depends_on_order` and
`StrategicGame.IsStrictlyDominatedByMixed` with an opponent restriction.

The general strict-deletion results (survivors nonempty, round bounds, order independence of
the terminal strict survivors) are not on this base; these exercises only certify individual
steps and terminal states.

## Exercises

* `coordTable`: the common-payoff game `[[1,1],[1,0]]`.
  `coord_deletion_depends_on_order`: deleting the second row first, or the second column first,
  reaches two different terminal rectangles, here with the same payoff image `{(1,1)}`.
* `tie_not_weakDominanceStep`: boundary case; everywhere-tied alternatives never justify a weak
  deletion.
* `elimTable`, `elimGame`: rows T, M, B with row utilities `(4,0)`, `(0,4)`, `(1,1)` and column
  utilities `(1,2)`, `(1,2)`, `(3,0)`.
  `elim_pure_stall`: no single pure weak deletion applies to the full game.
  `elim_step_one`, `elim_step_two`, `elim_step_three`: the half-half mixture of T and M removes B;
  then R removes L against the surviving rows; then M removes T against the surviving column.
  `elim_step_two_needs_restriction`, `elim_step_three_needs_restriction`: neither later step is
  available in the unrestricted game.
* `orderDependence_payoff_images_ne`: the two endings of the order-dependence theorem differ in
  payoff.
-/

namespace MathlibExtTest.GameTheory.StrategicFormExercises

open MathlibExt.GameTheory
open MathlibExt.GameTheory.StrategicGame
open Convexity Finset Relation

/-- Common payoffs `[[1,1],[1,0]]`, as (row, column) pairs. -/
def coordTable : Fin 2 × Fin 2 → ℕ × ℕ
  | (1, 1) => (0, 0)
  | _ => (1, 1)

/-- **Weak deletion is order dependent, even with a common payoff.** Deleting row `1` first
reaches the terminal rectangle `{0} × {0,1}`; deleting column `1` first reaches the terminal
rectangle `{0,1} × {0}`. Both have payoff image `{(1,1)}`. -/
theorem coord_deletion_depends_on_order :
    let full : Finset (Fin 2) × Finset (Fin 2) := (univ, univ)
    let top : Finset (Fin 2) × Finset (Fin 2) := ({0}, univ)
    let left : Finset (Fin 2) × Finset (Fin 2) := (univ, {0})
    let step := WeakDominanceStep coordTable
    step full top ∧ step full left ∧ (∀ next, ¬ step top next) ∧ (∀ next, ¬ step left next) ∧
      top ≠ left ∧ (top.1 ×ˢ top.2).image coordTable = {(1, 1)} ∧
      (left.1 ×ˢ left.2).image coordTable = {(1, 1)} := by
  intro full top left step
  have dropRow : step full top := by
    rw [show top = (univ.erase 1, univ) by decide]
    exact .row (mem_univ 1) (mem_univ 0) (Pi.lt_def.mpr (by decide))
  have dropCol : step full left := by
    rw [show left = (univ, univ.erase 1) by decide]
    exact .col (mem_univ 1) (mem_univ 0) (Pi.lt_def.mpr (by decide))
  exact ⟨dropRow, dropCol, not_weakDominanceStep_of_constant (v := (1, 1)) (by decide),
    not_weakDominanceStep_of_constant (v := (1, 1)) (by decide), by decide, by decide,
    by decide⟩

/-- Boundary: in a constant two-by-two game no alternative is strictly better anywhere, so the
full game admits no weak deletion. -/
theorem tie_not_weakDominanceStep (v : ℕ × ℕ) (next : Finset (Fin 2) × Finset (Fin 2)) :
    ¬ WeakDominanceStep (fun _ : Fin 2 × Fin 2 => v) (univ, univ) next :=
  not_weakDominanceStep_of_constant (fun _ _ _ _ => rfl) next

/-- Rows T, M, B against columns L, R, as (row, column) utility pairs. -/
def elimTable (p : Fin 3 × Fin 2) : ℕ × ℕ :=
  ![![(4, 1), (0, 2)], ![(0, 1), (4, 2)], ![(1, 3), (1, 0)]] p.1 p.2

/-- **Pure-only elimination stalls.** No surviving pure row or column weakly dominates another
in the full game. -/
theorem elim_pure_stall (next : Finset (Fin 3) × Finset (Fin 2)) :
    ¬ WeakDominanceStep elimTable (univ, univ) next := by
  intro step
  cases step with
  | row hr hr' better =>
    rename_i r r'
    rw [Pi.lt_def] at better
    revert better
    fin_cases r <;> fin_cases r' <;> decide
  | col hc hc' better =>
    rename_i c c'
    rw [Pi.lt_def] at better
    revert better
    fin_cases c <;> fin_cases c' <;> decide

/-- The same table as a strategic game with real utilities. -/
def elimGame : StrategicGame (Fin 2) RowColAct where
  payoff i σ := if i = 0 then ((elimTable (σ 0, σ 1)).1 : ℝ) else ((elimTable (σ 0, σ 1)).2 : ℝ)
  strategy_nonempty i := ⟨⟨0, by fin_cases i <;> decide⟩⟩

/-- Survivors after the first round: rows T, M and both columns. -/
def survivorsOne : ∀ j, Set (RowColAct j) := fun _ => {a | a.val < 2}

/-- Survivors after the second round: the column R (the row restriction is ignored when the
row player is compared). -/
def survivorsTwo : ∀ j, Set (RowColAct j) := fun j => {a | j = 1 → a.val = 1}

theorem elimGame_rowCost_sum (q : StdSimplex ℝ (RowColAct 0)) (σ : ∀ j, RowColAct j) :
    (∑ b : RowColAct 0, q.weights b * (-elimGame.payoff 0 (Function.update σ 0 b))) =
      -(q.weights 0 * (elimTable (0, σ 1)).1 + q.weights 1 * (elimTable (1, σ 1)).1 +
        q.weights 2 * (elimTable (2, σ 1)).1) := by
  change (∑ b : Fin 3, _) = _
  simp [Fin.sum_univ_three, elimGame, Function.update]

theorem elimGame_colCost_sum (q : StdSimplex ℝ (RowColAct 1)) (σ : ∀ j, RowColAct j) :
    (∑ b : RowColAct 1, q.weights b * (-elimGame.payoff 1 (Function.update σ 1 b))) =
      -(q.weights 0 * (elimTable (σ 0, 0)).2 + q.weights 1 * (elimTable (σ 0, 1)).2) := by
  change (∑ b : Fin 2, _) = _
  simp [Fin.sum_univ_two, elimGame, Function.update]

/-- Every row is T, M or B. -/
theorem row_cases (a : RowColAct 0) : a = 0 ∨ a = 1 ∨ a = 2 := by
  change Fin 3 at a
  fin_cases a <;> simp

/-- Round one: the half-half mixture of T and M strictly dominates B (it earns `2` against
either column, B earns `1`). The witness is supported on the surviving rows T and M. -/
theorem elim_step_one : elimGame.IsStrictlyDominatedByMixed 0 (2 : Fin 3) halfTM := by
  intro σ _
  obtain ⟨h0, h1, h2⟩ := halfTM_weights
  rw [elimGame_rowCost_sum, h0, h1, h2]
  rcases col_cases (σ 1) with hb | hb <;>
    simp [hb, elimGame, elimTable, Function.update] <;> norm_num

/-- Round two: once B is removed, R strictly dominates L for the column player (`2 > 1` against
T and M). -/
theorem elim_step_two :
    elimGame.IsStrictlyDominatedByMixed 1 (0 : Fin 2) (StdSimplex.single 1) survivorsOne := by
  intro σ hσ
  have hrow : (σ 0).val < 2 := hσ 0 (by simp)
  rw [elimGame_colCost_sum]
  rcases row_cases (σ 0) with ha | ha | ha
  · simp [ha, elimGame, elimTable, Function.update, StdSimplex.weights_single]
  · simp [ha, elimGame, elimTable, Function.update, StdSimplex.weights_single]
  · rw [ha] at hrow
    exact absurd hrow (by decide)

/-- Without the round-one restriction, no column mixture dominates L: only L earns `3`
against B. -/
theorem elim_step_two_needs_restriction (q : StdSimplex ℝ (RowColAct 1)) :
    ¬ elimGame.IsStrictlyDominatedByMixed 1 (0 : Fin 2) q := by
  intro h
  have hB := h (rc 2 0) (by simp)
  have hT := h (rc 0 0) (by simp)
  rw [elimGame_colCost_sum] at hB hT
  have hs := q.total_of_fintype
  change ∑ b : Fin 2, q.weights b = 1 at hs
  rw [Fin.sum_univ_two] at hs
  have n0 := q.weights_nonneg 0
  have n1 := q.weights_nonneg 1
  simp [elimGame, elimTable, Function.update] at hB hT
  nlinarith

/-- Round three: against the surviving column R, M (utility `4`) strictly dominates T
(utility `0`). -/
theorem elim_step_three :
    elimGame.IsStrictlyDominatedByMixed 0 (0 : Fin 3) (StdSimplex.single 1) survivorsTwo := by
  intro σ hσ
  have hcol : (σ 1).val = 1 := hσ 1 (by simp) rfl
  have hb : σ 1 = 1 := Fin.ext hcol
  rw [elimGame_rowCost_sum]
  simp [hb, elimGame, elimTable, Function.update, StdSimplex.weights_single]

/-- Without the round-two restriction M does not dominate T: T earns `4` against L. -/
theorem elim_step_three_needs_restriction :
    ¬ elimGame.IsStrictlyDominatedByMixed 0 (0 : Fin 3) (StdSimplex.single 1) := by
  intro h
  have hL := h (rc 0 0) (by simp)
  rw [elimGame_rowCost_sum] at hL
  norm_num [elimGame, elimTable, Function.update, StdSimplex.weights_single] at hL

/-- The terminal survivors `{M} × {R}` of the three rounds pay `(4, 2)`. -/
theorem elim_terminal_payoff : elimTable (1, 1) = (4, 2) := rfl

/-- In the three-by-two order-dependence example, the two maximal deletion orders end with
different payoff images. -/
theorem orderDependence_payoff_images_ne :
    ((({1, 2} : Finset (Fin 3)).product ({1} : Finset (Fin 2))).image orderDependencePayoff) ≠
      ((({0, 1} : Finset (Fin 3)).product ({0} : Finset (Fin 2))).image orderDependencePayoff) :=
  iteratedWeakDominance_depends_on_order.2.2.2.2.2.2.2

end MathlibExtTest.GameTheory.StrategicFormExercises
