/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.OmegaExecution
import CSLibExt.Logics.KripkeStructure
import CSLibExt.Logics.CTLStarSemantics
import CSLibExt.Logics.LTL.ModelChecking

open Cslib
open Cslib.KripkeStructure
open Std.Tactic.BVDecide

private def toggle : KripkeStructure Bool Unit where
  lts := ⟨fun s _ t => t = !s⟩
  initial := {false}
  label s _ := s = true

-- The two edges, initial state, and valuation are checked independently of paths.
example : toggle.lts.Tr false () true ∧ toggle.lts.Tr true () false ∧
    ¬toggle.lts.Tr false () false ∧ ¬toggle.lts.Tr true () true := by
  change (true = !false) ∧ (false = !true) ∧ ¬(false = !false) ∧ ¬(true = !true)
  decide

example : false ∈ toggle.initial ∧ true ∉ toggle.initial ∧
    toggle.label true () ∧ ¬toggle.label false () := by
  change false = false ∧ true ≠ false ∧ true = true ∧ false ≠ true
  decide

example : Finite Bool := inferInstance

private theorem toggle_successors (s : Bool) : ∃ t, toggle.lts.Tr s () t :=
  ⟨!s, rfl⟩

-- The existing seriality API verifies the successors independently of the new equivalence.
example : CTL.Serial toggle.lts :=
  CTL.serial_of_unit_step toggle_successors

example : CTL.Serial toggle.lts :=
  toggle.serial_iff.mpr toggle_successors

private def alternating (s : Bool) : ℕ → Bool
  | 0 => s
  | i + 1 => !(alternating s i)

private theorem alternating_execution (s : Bool) :
    toggle.lts.OmegaExecution ⟨alternating s⟩ (.const ()) :=
  fun _ => rfl

private theorem alternating_path (s : Bool) : toggle.lts.OmegaRun (alternating s) :=
  LTS.omegaRun_of_omegaExecution (alternating_execution s)

example (s : Bool) : toggle.lts.OmegaRun (alternating s) :=
  (toggle.omegaRun_iff _).mpr fun _ => rfl

-- Both starting states give paths, but only the path starting at false is initialized.
example : LTL.ModelChecking.IsRun toggle.lts toggle.initial ⟨alternating false⟩ :=
  (LTL.ModelChecking.isRun_iff _ _ _).mpr ⟨rfl, fun _ => ⟨(), rfl⟩⟩

example : toggle.lts.OmegaRun (alternating true) ∧
    ¬LTL.ModelChecking.IsRun toggle.lts toggle.initial ⟨alternating true⟩ := by
  refine ⟨alternating_path true, fun h => ?_⟩
  have hstart : true = false := ((LTL.ModelChecking.isRun_iff _ _ _).mp h).1
  cases hstart

-- A legal first step is not enough: the sequence false, true, true, ... fails at index one.
example : ¬toggle.lts.OmegaRun (fun i => i != 0) := by
  intro h
  obtain ⟨_, hExec⟩ := LTS.omegaExecution_of_omegaRun h
  have hstep : true = false := hExec 1
  cases hstep

example : ¬toggle.lts.OmegaRun (fun i => i != 0) := by
  intro h
  have hstep : true = false := (toggle.omegaRun_iff _).mp h 1
  cases hstep

-- The first state being initial does not make a non-path into a run.
example : ¬LTL.ModelChecking.IsRun toggle.lts toggle.initial (.const false) := by
  intro h
  obtain ⟨a, ha⟩ := ((LTL.ModelChecking.isRun_iff _ _ _).mp h).2 0
  cases a
  have hstep : false = true := ha
  cases hstep

private def deadlock : KripkeStructure Bool Unit where
  lts := ⟨fun s _ t => s = false ∧ t = false⟩
  initial := {false}
  label _ _ := False

-- The only reachable state has a successor, but the other state is deadlocked.
example : LTL.ModelChecking.IsRun deadlock.lts deadlock.initial (.const false) :=
  (LTL.ModelChecking.isRun_iff _ _ _).mpr ⟨rfl, fun _ => ⟨(), rfl, rfl⟩⟩

-- Seriality would extend the zero-step run at true to an impossible execution.
example : ¬CTL.Serial deadlock.lts := by
  intro h
  obtain ⟨w, hstart, hw⟩ := CTL.exists_omegaRun_extending_of_serial h
    (LTS.finiteRun_zero (ss := fun _ => true))
  obtain ⟨_, hExec⟩ := LTS.omegaExecution_of_omegaRun hw
  have hbad : w 0 = false := (hExec 0).1
  rw [hstart 0 (Nat.le_refl 0)] at hbad
  cases hbad

example : ¬CTL.Serial deadlock.lts := by
  intro h
  obtain ⟨_, ht⟩ := deadlock.serial_iff.mp h true
  have hbad : true = false := ht.1
  cases hbad

private def empty : KripkeStructure Empty Unit where
  lts := ⟨fun s _ _ => nomatch s⟩
  initial := ∅
  label _ _ := False

example : CTL.Serial empty.lts :=
  CTL.serial_of_unit_step fun s => nomatch s

example : CTL.Serial empty.lts ∧ ¬(∃ w, empty.lts.OmegaRun w) := by
  constructor
  · exact empty.serial_iff.mpr fun s => nomatch s
  · exact fun ⟨w, _⟩ => nomatch w 0

private def bitModel : KripkeStructure (Fin 1 → Bool) Bool :=
  ofFormulas (.not (.literal 0))
    (.gate .and (.not (.literal (.inl 0))) (.literal (.inr 0)))
    (fun p => if p then .literal 0 else .not (.literal 0))

private def zero : Fin 1 → Bool := fun _ => false
private def one : Fin 1 → Bool := fun _ => true

-- Initial states and labels differ, and the two atoms have opposite truth tables.
example : zero ∈ bitModel.initial ∧ one ∉ bitModel.initial ∧
    bitModel.label zero false ∧ ¬bitModel.label one false ∧
    ¬bitModel.label zero true ∧ bitModel.label one true := by
  simp [bitModel, mem_initial_ofFormulas_iff, label_ofFormulas_iff, zero, one]

-- Of the four ordered pairs, only (0, 1) is a transition.
example : bitModel.lts.Tr zero () one ∧ ¬bitModel.lts.Tr one () zero ∧
    ¬bitModel.lts.Tr zero () zero ∧ ¬bitModel.lts.Tr one () one := by
  simp [bitModel, tr_ofFormulas_iff, Gate.eval, zero, one]

-- With zero variables, the constant formulas still describe the unique empty vector.
example : ∃! s, s ∈ (ofFormulas (n := 0) (.const true) (.const false)
    (fun _ : Unit => .const false)).initial := by
  refine ⟨Fin.elim0, (mem_initial_ofFormulas_iff _ _ _ _).mpr rfl, fun t _ => ?_⟩
  funext i
  exact i.elim0

-- The projections are direct inputs to the existing CTL* semantics: E X p at false.
example : CTLStar.StateSat toggle.lts toggle.label (.exists (.next (.state (.atom ())))) false := by
  refine (CTLStar.stateSat_exists_unit_iff _ _).mpr
    ⟨alternating false, rfl, (toggle.omegaRun_iff _).mp (alternating_path false), ?_⟩
  rw [CTLStar.pathSat_next, CTLStar.pathSat_state_shift, CTLStar.stateSat_atom_iff]
  rfl
