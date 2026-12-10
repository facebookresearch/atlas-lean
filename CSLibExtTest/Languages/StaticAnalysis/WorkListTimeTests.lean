/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.WorkListTime
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases

/-! # Operation-count tests for the simple work-list algorithm -/

open Cslib.StaticAnalysis.WorkList Function Order
open scoped BigOperators

private def propagate : (Fin 2 → Bool) →o (Fin 2 → Bool) where
  toFun x i := if i = 0 then true else x 0
  monotone' x y h i := by
    by_cases hi : i = 0
    · simp [hi]
    · simpa [hi] using h (0 : Fin 2)

private def dependents (i : Fin 2) : Finset (Fin 2) := if i = 0 then {1} else ∅

private def start : RelSeries (Set.ofPred (uncurry (Step propagate dependents))) :=
  .singleton _ (⊥, Finset.univ)

private def earlyFirst : RelSeries (Set.ofPred (uncurry (Step propagate dependents))) :=
  start.snoc _ (Step.update (i := 0) (by decide) (by decide))

private def early : RelSeries (Set.ofPred (uncurry (Step propagate dependents))) :=
  earlyFirst.snoc _ (Step.update (i := 1) (by decide) (by decide))

private def lateFirst : RelSeries (Set.ofPred (uncurry (Step propagate dependents))) :=
  start.snoc _ (Step.keep (i := 1) (by decide) (by decide))

private def lateSecond : RelSeries (Set.ofPred (uncurry (Step propagate dependents))) :=
  lateFirst.snoc _ (Step.update (i := 0) (by decide) (by decide))

private def late : RelSeries (Set.ofPred (uncurry (Step propagate dependents))) :=
  lateSecond.snoc _ (Step.update (i := 1) (by decide) (by decide))

-- Visiting 0 first attempts to add 1 when 1 is already pending: only one copy is visited,
-- but the attempted addition still costs one unit. At k = 2 the charges are 7 and 5.
example : earlyFirst.last.2 = {1} ∧ early.last = (![true, true], ∅) ∧ early.length = 2 := by
  decide

example : ∃ q : Fin early.length → ℕ, (∀ i, StepCharge 2 (early.step i) (q i)) ∧
    2 * Fintype.card (Fin 2) + 1 + ∑ i, q i = 17 := by
  refine ⟨![7, 5], ?_, by decide⟩
  intro i
  fin_cases i
  · exact StepCharge.update (i := (0 : Fin 2)) (by decide) (by decide)
  · exact StepCharge.update (i := (1 : Fin 2)) (by decide) (by decide)

-- Visiting 1 before 0 first keeps its value, then 0's change requeues 1. The extra visit costs 4.
example : lateFirst.last.2 = {0} ∧ lateSecond.last.2 = {1} ∧
    late.last = (![true, true], ∅) ∧ late.length = 3 := by
  decide

example : ∃ q : Fin late.length → ℕ, (∀ i, StepCharge 2 (late.step i) (q i)) ∧
    2 * Fintype.card (Fin 2) + 1 + ∑ i, q i = 21 := by
  refine ⟨![4, 7, 5], ?_, by decide⟩
  intro i
  fin_cases i
  · exact StepCharge.keep (i := (1 : Fin 2)) (by decide) (by decide)
  · exact StepCharge.update (i := (0 : Fin 2)) (by decide) (by decide)
  · exact StepCharge.update (i := (1 : Fin 2)) (by decide) (by decide)

private def constantBot : (Fin 1 → Bool) →o (Fin 1 → Bool) where
  toFun _ := ⊥
  monotone' _ _ _ := le_rfl

private def noDeps : Fin 1 → Finset (Fin 1) := fun _ => ∅

private def oneStart : RelSeries (Set.ofPred (uncurry (Step constantBot noDeps))) :=
  .singleton _ (⊥, Finset.univ)

private def oneKeep : RelSeries (Set.ofPred (uncurry (Step constantBot noDeps))) :=
  oneStart.snoc _ (Step.keep (i := 0) (by decide) (by decide))

-- With c = 0, the zero-iteration prefix reserves only initialization and the final test.
example : ∃ q : Fin oneStart.length → ℕ, (∀ i, StepCharge 3 (oneStart.step i) (q i)) ∧
    2 * Fintype.card (Fin 1) + 1 + ∑ i, q i = 3 := by
  exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by decide⟩

private theorem oneKeep_charge (i : Fin oneKeep.length) : StepCharge 3 (oneKeep.step i) 5 := by
  fin_cases i
  exact StepCharge.keep (i := (0 : Fin 1)) (by decide) (by decide)

example : oneKeep.last.2 = ∅ ∧ oneKeep.length = 1 ∧
    (∀ i, StepCharge 3 (oneKeep.step i) 5) ∧
    2 * Fintype.card (Fin 1) + 1 + (∑ _i : Fin oneKeep.length, 5) = 8 := by
  exact ⟨by decide, by decide, oneKeep_charge, by decide⟩

private theorem bool_coheight : coheight (⊥ : Bool) = 1 := by
  apply le_antisymm
  · apply coheight_le_iff.mpr
    intro p _
    have hp : p.length < 2 := by simpa using p.length_lt_card
    exact_mod_cast (show p.length ≤ 1 by omega)
  · have h := coheight_add_one_le (show (⊥ : Bool) < ⊤ by decide)
    rw [coheight_top, zero_add] at h
    exact h

-- Keep the standard Boolean order and bottom; a set has supremum true iff it contains true.
noncomputable local instance : CompleteLattice Bool := by
  classical
  letI : SupSet Bool := ⟨fun s => if true ∈ s then true else false⟩
  have hlub (s : Set Bool) : IsLUB s (sSup s) := by
    change IsLUB s (if true ∈ s then true else false)
    by_cases ht : true ∈ s
    · rw [ite_eq_left ht]
      exact ⟨fun _ _ => le_top, fun _ hu => hu ht⟩
    · rw [ite_eq_right ht]
      refine ⟨?_, fun _ _ => bot_le⟩
      intro b hb
      cases b
      · exact le_rfl
      · exact (ht hb).elim
  exact { completeLatticeOfSup Bool hlub with
    bot := false
    bot_le := fun _ => bot_le }

-- Client of the uniform bound, rather than a source of the expected charges above.
example : 2 * Fintype.card (Fin 1) + 1 + (∑ _i : Fin oneKeep.length, 5) ≤ 15 := by
  have hdep : ∀ i j, j ∉ noDeps i → ∀ x a,
      constantBot (update x i a) j = constantBot x j := fun _ _ _ _ _ => rfl
  have hdeg (i : Fin 1) : (noDeps i).card ≤ 0 := by simp [noDeps]
  have hindeg (i : Fin 1) : (Finset.univ.filter fun j => i ∈ noDeps j).card ≤ 0 := by
    simp [noDeps]
  have hhead : oneKeep.head = (⊥, Finset.univ) := by simp [oneKeep, oneStart]
  have h := (run_charge_le (L := Bool) constantBot noDeps 1 0 3
    (by decide) (by decide) (by decide) bool_coheight hdep hdeg hindeg).2 oneKeep hhead
  exact (h.2.2 (fun _ => 5) oneKeep_charge).1
