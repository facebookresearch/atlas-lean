/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Hoare.CrashRecovery

/-! One-block tests for the crash-point, reboot, and repeated-recovery assertions. -/

namespace Cslib.Hoare.CrashRecovery.Tests

open Cslib.Hoare.AsyncDisk (Disk model Block)
open Cslib.Hoare.CrashHoareLogicWanted

private abbrev D := Disk 1 ℕ
private abbrev logic := crashHoareLogic 1 ℕ
private def cell (n : ℕ) : D := fun _ => some ⟨n, ∅⟩
private def dirty : D := fun _ => some ⟨1, {0}⟩

private theorem stable (n : ℕ) : (model 1 ℕ).crash (cell n) (cell n) := by
  rw [(model 1 ℕ).crash_spec]; exact fun _ => ⟨n, Or.inl rfl, rfl⟩

private theorem rollback : (model 1 ℕ).crash dirty (cell 0) := by
  rw [(model 1 ℕ).crash_spec]; exact fun _ => ⟨0, Or.inr (by simp), rfl⟩

private def mainCmd : Command 1 ℕ where
  executions := {e | e.outcome = .crashed dirty (cell 0)}
  crashLaw e he a b h := by
    obtain ⟨rfl, rfl⟩ := Outcome.crashed.inj (he.symm.trans h); exact rollback

-- Recovery can always return its current disk. On specified transitions it can instead
-- crash and reboot with the updated, stable cell. The crash law is part of the command.
private def retry (R : D → D → Prop) : Command 1 ℕ where
  executions := {e | match e.outcome with
    | .terminated d => d = e.start
    | .crashed a b => R e.start b ∧ (model 1 ℕ).crash a b}
  crashLaw e he a b ho := by
    change (match e.outcome with | .terminated d => d = e.start | .crashed a b => _) at he
    rw [ho] at he; exact he.2

private def next (s t : D) : Prop :=
  (s = cell 0 ∧ t = cell 1) ∨ (s = cell 1 ∧ t = cell 2)

private theorem returns (R : D → D → Prop) (s : D) : Restarts (retry R) s s :=
  .done ⟨s, .terminated s⟩ rfl rfl rfl

private theorem crashThen {R : D → D → Prop} {s d : D} (n : ℕ) (h : R s (cell n))
    (p : Restarts (retry R) (cell n) d) : Restarts (retry R) s d :=
  .crash ⟨s, .crashed (cell n) (cell n)⟩ _ _ ⟨h, stable n⟩ rfl rfl p

-- A direct return and a return after one reboot are safe. Two recovery crashes can
-- nevertheless reach 2; since the main command crashes to 0, the full specification fails.
private def early : Set D := {s | s = cell 0 ∨ s = cell 1}

example : cell 0 ∈ attemptPre (retry next) early (attemptPre (retry next) early Set.univ) ∧
    ¬ logic.recovery Set.univ mainCmd (retry next) (fun _ => early) := by
  have ne01 : cell 0 ≠ cell 1 := fun h => by cases congrFun h 0
  have no2 : cell 2 ∉ early := by
    rintro (eq | eq) <;> cases congrFun eq 0
  constructor
  · rintro ⟨s, o⟩ he rfl
    cases o with
    | terminated d => exact Or.inl he
    | crashed a b =>
      have move : next (cell 0) b := he.1
      rcases move with ⟨_, rfl⟩ | ⟨bad, _⟩
      · rintro ⟨s, o⟩ h rfl; cases o with
        | terminated d => exact Or.inr h
        | crashed _ _ => exact Set.mem_univ _
      · exact (ne01 bad).elim
  · intro h
    have ok := (logic.recovery_iff _ _ _ _).mp h ⟨cell 0, .crashed dirty (cell 0)⟩ rfl
      (Set.mem_univ _)
    rcases ok with ⟨_, eq, _⟩ | ⟨_, _, eq, ok⟩
    · cases eq
    · cases eq
      exact no2 (ok _ (crashThen 1 (Or.inl ⟨rfl, rfl⟩) (crashThen 2 (Or.inr ⟨rfl, rfl⟩)
        (returns _ _))))

-- A crash triple is about dirty (before reboot); the recovery assertion is about the
-- stable disk 0. It would be incorrect to require the at-crash disk itself to be 0.
example : logic.triple Set.univ mainCmd ∅ {dirty} ∧
    logic.recovery Set.univ mainCmd (retry (fun _ _ => False)) (fun _ => {cell 0}) ∧
    ¬ logic.triple Set.univ mainCmd ∅ {cell 0} := by
  refine ⟨(logic.triple_iff _ _ _ _).mpr (fun _ he _ => Or.inr ⟨_, _, he, rfl⟩), ?_, ?_⟩
  · apply (recovery_iff_exists_invariant ..).mpr
    refine ⟨{cell 0}, ?_, ?_⟩
    · intro _ _ e he _; change e.outcome = .crashed dirty (cell 0) at he; rw [he]; rfl
    · rintro s hs ⟨t, o⟩ he rfl; cases o with
      | terminated d => exact he.symm ▸ hs
      | crashed _ _ => exact he.1.elim
  · intro h
    have bad := (logic.triple_iff _ _ _ _).mp h ⟨cell 0, .crashed dirty (cell 0)⟩ rfl
      (Set.mem_univ _)
    rcases bad with ⟨_, eq, _⟩ | ⟨_, _, eq, hD⟩
    · cases eq
    · cases eq; change dirty = cell 0 at hD; cases congrFun hD 0

-- Infinite rebooting alone supplies no return and hence cannot falsify a partial
-- recovery postcondition, even the empty one. There is a legal crash from every disk.
example : logic.recovery Set.univ mainCmd mainCmd (fun _ => ∅) := by
  apply (recovery_iff_exists_invariant ..).mpr
  refine ⟨Set.univ, ?_, ?_⟩ <;> intro s hs e he eq <;>
    change e.outcome = .crashed dirty (cell 0) at he <;> rw [he] <;> exact Set.mem_univ _

-- The triple rule is useful but need not be necessary: identical crash-point assertions
-- forget which legal reboot a particular command actually records. Here the model also
-- allows dirty to persist 1, although the main command always reboots with 0.
example : ¬ ∃ C I : Set D,
    logic.triple Set.univ mainCmd {cell 0} C ∧
    logic.triple I (retry (fun _ _ => False)) {cell 0} C ∧
    ∀ a ∈ C, ∀ b, (model 1 ℕ).crash a b → b ∈ I := by
  rintro ⟨C, I, main, recov, reboot⟩
  have m := (logic.triple_iff _ _ _ _).mp main ⟨cell 0, .crashed dirty (cell 0)⟩ rfl
    (Set.mem_univ _)
  have hd : dirty ∈ C := by
    rcases m with ⟨_, eq, _⟩ | ⟨_, _, eq, ok⟩ <;> cases eq; exact ok
  have alsoLegal : (model 1 ℕ).crash dirty (cell 1) := by
    rw [(model 1 ℕ).crash_spec]; exact fun _ => ⟨1, Or.inl rfl, rfl⟩
  have impossible := (logic.triple_iff _ _ _ _).mp recov ⟨cell 1, .terminated (cell 1)⟩ rfl
    (reboot _ hd _ alsoLegal)
  rcases impossible with ⟨_, eq, ok⟩ | ⟨_, _, eq, _⟩ <;> cases eq
  change cell 1 = cell 0 at ok
  cases congrFun ok 0

-- Conversely, stable crash and reboot assertions give an ordinary sufficient proof.
example : logic.recovery Set.univ (retry (fun _ _ => False)) mainCmd
    (fun _ => Set.univ) := by
  apply recovery_of_crash_triples logic Set.univ Set.univ Set.univ
  · apply (logic.triple_iff _ _ _ _).mpr; intro e _ _
    cases ho : e.outcome with
    | terminated d => exact Or.inl ⟨d, rfl, Set.mem_univ _⟩
    | crashed a b => exact Or.inr ⟨a, b, rfl, Set.mem_univ _⟩
  · exact (logic.triple_iff _ _ _ _).mpr (fun _ he _ => Or.inr ⟨_, _, he, Set.mem_univ _⟩)
  · exact fun _ _ b _ => Set.mem_univ b

end Cslib.Hoare.CrashRecovery.Tests
