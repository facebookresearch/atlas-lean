/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Approximation.MaxTwoSatSignedObjective
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the signed MAX-2SAT objective -/

open Cslib.Algorithms.SAT.MaxSAT
open Cslib.Algorithms.SAT.MaxSAT.GoemansWilliamson
open scoped NNReal

private def assignment (i : Fin 2) : Bool := i == 1

-- The reference is negative: the positive sign on variable 0 represents false.
private noncomputable def sign (i : Option (Fin 2)) : ℝ :=
  if i = some 0 then 1 else -1

private lemma sign_values (i : Option (Fin 2)) : sign i = 1 ∨ sign i = -1 := by
  unfold sign
  split <;> simp

private lemma readsSign (i : Fin 2) : assignment i = true ↔ sign (some i) = sign none := by
  fin_cases i <;> norm_num [assignment, sign]

private def singleClause (C : Finset (Lit 2)) (hC : C.card ≤ 2) : Instance 2 Unit where
  clause _ := C
  card_le_two _ := hC
  weight _ := 1

private lemma singleClauseObjective (C : Finset (Lit 2)) (hC : C.card ≤ 2) :
    (singleClause C hC).sdpObjective (fun i j ↦ sign i * sign j) =
      if clauseSat assignment C then 1 else 0 := by
  classical
  rw [Instance.sdpObjective_sign_eq_satisfiedWeight _ sign assignment sign_values readsSign]
  by_cases h : clauseSat assignment C <;> simp [Instance.satisfiedWeight, singleClause, h]

example : (singleClause {} (by decide)).sdpObjective (fun i j ↦ sign i * sign j) = 0 := by
  rw [singleClauseObjective]
  simp [clauseSat]

example : (singleClause {(0, false)} (by decide)).sdpObjective
    (fun i j ↦ sign i * sign j) = 1 := by
  rw [singleClauseObjective]
  norm_num [clauseSat, assignment]

example : (singleClause {(0, true)} (by decide)).sdpObjective
    (fun i j ↦ sign i * sign j) = 0 := by
  rw [singleClauseObjective]
  norm_num [clauseSat, assignment]

example : (singleClause {(0, true), (1, false)} (by decide)).sdpObjective
    (fun i j ↦ sign i * sign j) = 0 := by
  rw [singleClauseObjective]
  norm_num [clauseSat, assignment, Finset.exists_mem_insert]

example : (singleClause {(0, true), (1, true)} (by decide)).sdpObjective
    (fun i j ↦ sign i * sign j) = 1 := by
  rw [singleClauseObjective]
  norm_num [clauseSat, assignment, Finset.exists_mem_insert]

-- These are distinct literals even though they use the same variable.
example : (singleClause {(0, true), (0, false)} (by decide)).sdpObjective
    (fun i j ↦ sign i * sign j) = 1 := by
  rw [singleClauseObjective]
  norm_num [clauseSat, assignment, Finset.exists_mem_insert]

private def repeated : Instance 2 (Fin 3) where
  clause i := if i = 2 then {(0, true), (1, true)} else {(0, false), (1, true)}
  card_le_two := by decide
  weight i := if i = 0 then 3 else if i = 1 then 7 else 0

-- Both occurrences count, and the third satisfied clause has zero weight.
example : repeated.sdpObjective (fun i j ↦ sign i * sign j) = 10 := by
  rw [Instance.sdpObjective_sign_eq_satisfiedWeight _ sign assignment sign_values readsSign]
  classical
  norm_num [Instance.satisfiedWeight, repeated, assignment, clauseSat, Fin.sum_univ_succ,
    Finset.exists_mem_insert]
