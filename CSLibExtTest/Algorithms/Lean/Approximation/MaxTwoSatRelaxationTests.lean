/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Approximation.MaxTwoSatRelaxation
import Mathlib.Tactic.NormNum

/-! # Tests for the weighted MAX-2SAT relaxation -/

open Cslib.Algorithms.SAT.MaxSAT
open Cslib.Algorithms.SAT.MaxSAT.GoemansWilliamson

/-- Reference sign `−1`, first variable false, second variable true. -/
private noncomputable def sign (i : Option (Fin 2)) : ℝ :=
  if i = some 0 then 1 else -1

private noncomputable def rankOne : Matrix (Option (Fin 2)) (Option (Fin 2)) ℝ :=
  fun i j => sign i * sign j

example : clauseScore rankOne {} = 0 := by
  simp [clauseScore]

example : clauseScore rankOne {(1, false)} = 0 := by
  norm_num [clauseScore, rankOne, polarity, sign]

example : clauseScore rankOne {(0, true), (1, false)} = 0 := by
  norm_num [clauseScore, rankOne, polarity, sign, Finset.sum_insert]

example : clauseScore rankOne {(0, true), (0, false)} = 1 := by
  norm_num [clauseScore, rankOne, polarity, sign, Finset.sum_insert]

example : clauseScore (1 : Matrix (Option (Fin 2)) (Option (Fin 2)) ℝ) {(0, true), (1, false)} =
    3 / 4 := by
  norm_num [clauseScore, Matrix.one_apply, polarity, Finset.sum_insert]

/-- Two separately weighted occurrences of the same clause. -/
private def duplicateClause : Instance 2 (Fin 2) where
  clause _ := {(0, false), (1, true)}
  card_le_two := by decide
  weight i := if i = 0 then 3 else 7

example : duplicateClause.sdpObjective rankOne = 10 := by
  norm_num [Instance.sdpObjective, duplicateClause, clauseScore, rankOne, polarity, sign,
    Fin.sum_univ_two, Finset.sum_insert]

example : duplicateClause.satisfiedWeight (fun i => i == 1) = 10 := by
  classical
  norm_num [Instance.satisfiedWeight, clauseSat, duplicateClause, Fin.sum_univ_two]

example (ε : ℝ) : ¬ duplicateClause.EpsilonOptimal ε (fun _ => 0) := by
  intro h
  have hn := h.1 none
  simp at hn

/-- Signed rank-one objective matches satisfied weight even with reference sign `−1`. -/
example : duplicateClause.sdpObjective rankOne =
    duplicateClause.satisfiedWeight (fun i => i == 1) := by
  refine duplicateClause.sdpObjective_sign_eq_satisfiedWeight sign (fun i => i == 1) ?_ ?_
  · intro o
    unfold sign
    split_ifs <;> simp
  · intro i
    fin_cases i
    · simp [sign]; norm_num
    · simp [sign]

/-- The relaxation value of `duplicateClause` is attained and bounds the assignment weight `10`. -/
example : IsGreatest duplicateClause.relaxationValues duplicateClause.relaxationValue ∧
    10 ≤ duplicateClause.relaxationValue := by
  obtain ⟨hgr, hub⟩ := duplicateClause.relaxationValue_isGreatest_and_upper_bound
  refine ⟨hgr, ?_⟩
  have hsat : duplicateClause.satisfiedWeight (fun i => i == 1) = 10 := by
    classical
    norm_num [Instance.satisfiedWeight, clauseSat, duplicateClause, Fin.sum_univ_two]
  simpa [hsat] using hub (fun i => i == 1)
