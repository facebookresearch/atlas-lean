/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.MuCalculusBisimulation

open Cslib.Modal Cslib.Modal.MuCalculus

private def singleLoop : KripkeModel Bool Unit :=
  ⟨⟨true⟩, fun x y => x = true ∧ y = true, fun x _ => x = true⟩

private def doubleLoop : KripkeModel (Bool × Bool) Unit :=
  ⟨⟨(true, false)⟩, fun x y => x.1 = true ∧ y.1 = true, fun x _ => x.1 = true⟩

-- The source loop is related to both target loops, and the dead points remain unrelated.
private def related (x : Bool) (y : Bool × Bool) : Prop := x = true ∧ y.1 = true

private theorem loops : Bisimulation singleLoop doubleLoop related where
  atom_iff hr _ := ⟨fun _ => hr.2, fun _ => hr.1⟩
  forth hr edge := ⟨(true, false), ⟨hr.2, rfl⟩, ⟨edge.2, rfl⟩⟩
  back hr edge := ⟨true, ⟨hr.1, rfl⟩, ⟨rfl, edge.2⟩⟩

private def sourceEnv (_ : Nat) (x : Bool) : Prop := x = true
private def targetEnv (_ : Nat) (y : Bool × Bool) : Prop := y.1 = true

private theorem envAgree (n : Nat) (x : Bool) (y : Bool × Bool) (hr : related x y) :
    sourceEnv n x ↔ targetEnv n y := ⟨fun _ => hr.2, fun _ => hr.1⟩

example : sat doubleLoop targetEnv (.mu (.or (.var 1) (.dia (.var 0)))) (true, true) := by
  apply (loops.sat_muCalculus_iff _ sourceEnv targetEnv envAgree ⟨rfl, rfl⟩).mp
  exact fun S hS => hS true (Or.inl rfl)

example : sat doubleLoop targetEnv (.nu (.dia (.and (.var 0) (.var 1)))) (true, false) := by
  apply (loops.sat_muCalculus_iff _ sourceEnv targetEnv envAgree ⟨rfl, rfl⟩).mp
  refine ⟨fun x => x = true, ?_, rfl⟩
  intro x hx
  exact ⟨true, ⟨hx, rfl⟩, rfl, rfl⟩

-- Same worlds and edges, but an unrelated environment changes the truth of an open formula.
example : ¬ sat doubleLoop (fun _ _ => False) (.mu (.var 1)) (true, false) := by
  intro hs
  exact hs (fun _ => False) (fun _ h => h)
