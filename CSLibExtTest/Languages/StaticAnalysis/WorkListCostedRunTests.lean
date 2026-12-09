/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.WorkListCostedRun
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/-! # Operation-charge tests for costed runs of the simple work-list algorithm -/

open Cslib.StaticAnalysis.WorkList

private def propagate : (Fin 2 → Bool) →o (Fin 2 → Bool) where
  toFun x i := if i = 0 then true else x 0
  monotone' x y h i := by
    by_cases hi : i = 0
    · simp [hi]
    · simpa [hi] using h (0 : Fin 2)

private def dependents (i : Fin 2) : Finset (Fin 2) := if i = 0 then {1} else ∅

private def unitCosts : OperationCosts (Fin 2) Bool :=
  ⟨fun _ => 1, 1, fun _ => 1, fun _ => 1, fun _ _ => 1, fun _ => 1⟩

-- Node 1 keeps its value at the start: the emptiness test, its removal and its constraint.
example : iterationCost propagate dependents unitCosts (⊥, Finset.univ) 1 = 3 := by
  have h : propagate (⊥ : Fin 2 → Bool) 1 = (⊥ : Fin 2 → Bool) 1 := by decide
  simp only [iterationCost]
  rw [ite_eq_left h]
  norm_num [unitCosts]

-- Node 0 changes: also enumeration and one addition, although node 1 is already queued.
example : iterationCost propagate dependents unitCosts (⊥, Finset.univ) 0 = 5 := by
  have h : propagate (⊥ : Fin 2 → Bool) 0 ≠ (⊥ : Fin 2 → Bool) 0 := by decide
  simp only [iterationCost]
  rw [ite_eq_right h]
  norm_num [unitCosts, dependents, Finset.sum_singleton]

-- One iteration at node 1, then the final emptiness test of the reflexive case.
example : CostedRun propagate dependents unitCosts (⊥, Finset.univ)
    (nextState propagate dependents (⊥, Finset.univ) 1) 4 := by
  have run := CostedRun.cons (cost := unitCosts)
    (s := ((⊥ : Fin 2 → Bool), (Finset.univ : Finset (Fin 2)))) 1 (Finset.mem_univ 1)
    (nextState_step propagate dependents (⊥, Finset.univ) 1 (Finset.mem_univ 1))
    (CostedRun.refl _)
  have h4 : iterationCost propagate dependents unitCosts (⊥, Finset.univ) 1 +
      unitCosts.emptyTest = 4 := by
    have h : propagate (⊥ : Fin 2 → Bool) 1 = (⊥ : Fin 2 → Bool) 1 := by decide
    simp only [iterationCost]
    rw [ite_eq_left h]
    norm_num [unitCosts]
  rw [h4] at run
  exact run

-- One iteration at node 0, then the final emptiness test of the reflexive case.
example : CostedRun propagate dependents unitCosts (⊥, Finset.univ)
    (nextState propagate dependents (⊥, Finset.univ) 0) 6 := by
  have run := CostedRun.cons (cost := unitCosts)
    (s := ((⊥ : Fin 2 → Bool), (Finset.univ : Finset (Fin 2)))) 0 (Finset.mem_univ 0)
    (nextState_step propagate dependents (⊥, Finset.univ) 0 (Finset.mem_univ 0))
    (CostedRun.refl _)
  have h6 : iterationCost propagate dependents unitCosts (⊥, Finset.univ) 0 +
      unitCosts.emptyTest = 6 := by
    have h : propagate (⊥ : Fin 2 → Bool) 0 ≠ (⊥ : Fin 2 → Bool) 0 := by decide
    simp only [iterationCost]
    rw [ite_eq_right h]
    norm_num [unitCosts, dependents, Finset.sum_singleton]
  rw [h6] at run
  exact run
