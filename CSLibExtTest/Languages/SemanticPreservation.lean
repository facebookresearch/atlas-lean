/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.SemanticPreservation
import Mathlib.Data.Nat.Prime.Defs

/-! Clients of the observational preservation profile. -/

namespace SemanticPreservationTest

open Cslib.Languages.SemanticPreservation Cslib.Security.SecureCompilation

private abbrev Obs := Observation Nat Nat
private def prints (n : Nat) : Obs := .terminated [n] (some 0)
private def fault : Obs := .terminated [] none

-- Different whole-program types and different linking signatures. The programs, not just
-- the language pair, determine the trace set under comparison.
private def source : Language Obs Nat Unit Nat where
  link _ n := n
  behavior n := {prints n}

private def target : Language Obs Bool Bool Bool where
  link a b := a && b
  behavior b := {prints (if b then 11 else 7)}

private def compare (n : Nat) (b : Bool) :=
  profile source.behavior target.behavior n b wrongObservations

private def primeOutput : {p : Set Obs // p ⊆ wrongObservationsᶜ} :=
  ⟨{x | ∃ n, Nat.Prime n ∧ x = prints n}, by rintro _ ⟨_, _, rfl⟩; exact id⟩

private theorem sameOutput : (compare 7 false).bisimulation := rfl

private theorem sameForward : (compare 7 false).forward := (bisimulation_iff.mp sameOutput).1
private theorem sameBackward : (compare 7 false).backward := (bisimulation_iff.mp sameOutput).2
private theorem sameSafeForward : (compare 7 false).safeForward :=
  safeForward_of_forward sameForward
private theorem sameSafeBackward : (compare 7 false).safeBackward :=
  safeBackward_of_safeForward_of_source_nonempty_of_target_subsingleton ⟨prints 7, rfl⟩
    Set.subsingleton_singleton sameSafeForward
private theorem sameSpec : (compare 7 false).preservesSpec primeOutput :=
  preservesSpec_of_safeBackward sameSafeBackward primeOutput
private theorem sameSafety : (compare 7 false).preservesSafety :=
  preservesSafety_of_safeBackward sameSafeBackward

-- A pass may change which prime is printed. Both programs actually satisfy this spec.
private theorem distinctPrimeOutputs : source.SatisfiesTraceProperty 7 primeOutput.val ∧
    (compare 7 true).preservesSpec primeOutput ∧ ¬ (compare 7 true).backward := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x (rfl : x = prints 7)
    exact ⟨7, by decide, rfl⟩
  · rintro _ x (rfl : x = prints 11)
    exact ⟨11, by decide, rfl⟩
  · intro h
    have bad : prints 11 = prints 7 := h (show prints 11 ∈ target.behavior true from rfl)
    cases bad

private theorem observationBoundaries (xs : List Nat) (stream : Nat → Nat) :
    (.diverged xs : Obs) ∉ wrongObservations ∧ (.infinite stream : Obs) ∉ wrongObservations ∧
    (.terminated xs none : Obs) ∈ wrongObservations ∧
    (.diverged xs : Obs) ≠ .terminated xs none ∧
    (.terminated xs (some 1) : Obs) ≠ .terminated xs (some 2) := by
  refine ⟨id, id, trivial, ?_, ?_⟩ <;> intro h <;> cases h

private def between (a b : Set Obs) := profile (fun _ : Unit => a) (fun _ : Bool => b) () true
  wrongObservations

-- On an unsafe-only source neither restricted simulation demands an observation.
private theorem onlyWrong : (between {fault} {prints 7}).safeForward ∧
    (between {fault} {prints 7}).safeBackward ∧ ¬ (between {fault} {prints 7}).forward := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨(rfl : x = fault), good⟩
    exact (good trivial).elim
  · intro safe
    exact (safe (show fault ∈ ({fault} : Set Obs) from rfl) trivial).elim
  · intro h
    have bad : fault = prints 7 := h (show fault ∈ ({fault} : Set Obs) from rfl)
    cases bad

-- A wrong alternative does not discharge the obligation to transport the good alternative.
private theorem mixedSource : (between {prints 7, fault} {fault}).safeBackward ∧
    ¬ (between {prints 7, fault} {fault}).safeForward := by
  constructor
  · intro safe
    exact (safe (Set.mem_insert_of_mem _ (Set.mem_singleton fault)) trivial).elim
  · intro h
    have bad : prints 7 = fault := h ⟨Set.mem_insert _ _, id⟩
    cases bad

-- Both arrows towards backward inclusion can fail without a source witness.
private theorem emptySource : ({prints 7} : Set Obs).Subsingleton ∧
    (between ∅ {prints 7}).forward ∧ (between ∅ {prints 7}).safeForward ∧
    ¬ (between ∅ {prints 7}).backward ∧ ¬ (between ∅ {prints 7}).safeBackward := by
  refine ⟨Set.subsingleton_singleton, Set.empty_subset _, fun _ h => h.1.elim, ?_, ?_⟩
  · exact fun h => h (show prints 7 ∈ ({prints 7} : Set Obs) from rfl)
  · exact fun h => h (Set.empty_subset _) (show prints 7 ∈ ({prints 7} : Set Obs) from rfl)

-- Both reverse arrows can fail without a target witness, even for a safe singleton source.
private theorem emptyTarget : ({prints 7} : Set Obs).Subsingleton ∧
    (between {prints 7} ∅).backward ∧ (between {prints 7} ∅).safeBackward ∧
    ¬ (between {prints 7} ∅).forward ∧ ¬ (between {prints 7} ∅).safeForward := by
  refine ⟨Set.subsingleton_singleton, Set.empty_subset _, fun _ => Set.empty_subset _, ?_, ?_⟩
  · exact fun h => h (show prints 7 ∈ ({prints 7} : Set Obs) from rfl)
  · exact fun h => h ⟨show prints 7 ∈ ({prints 7} : Set Obs) from rfl, id⟩

-- Choosing just one of two permissible outputs is backward inclusion but not equality.
private theorem selectOne : (between {prints 7, prints 11} {prints 7}).backward ∧
    ¬ (between {prints 7, prints 11} {prints 7}).bisimulation := by
  constructor
  · rintro x (rfl : x = prints 7)
    exact Set.mem_insert _ _
  · intro h
    have f := (bisimulation_iff.mp h).1
    have bad : prints 11 = prints 7 := f (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    cases bad

open Cslib.Languages.ProgramBehaviors

private def toy := profile (observedBeh nondetToy) (observedBeh detToy) .a .a wrongObservations

private theorem toyRefinement : toy.safeBackward ∧ ¬ toy.bisimulation :=
  ⟨(safeBackward_iff_preserves2 ..).2 preserves2_nondet_to_det,
   fun h => preserves1_fails_nondet_to_det ((bisimulation_iff_preserves1 ..).1 h)⟩

private theorem toyHasBehavior : (observedBeh detToy .a).Nonempty := observedBeh_nonempty _ _

end SemanticPreservationTest
