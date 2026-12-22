/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.BoundedMorphismPaths

open Cslib.Modal

private def cycle : KripkeModel Bool Unit := ⟨⟨false⟩, fun a b => b = !a, fun _ _ => True⟩

private def tagged : KripkeModel (Bool × Bool) Unit :=
  ⟨⟨(false, false)⟩, fun a b => b.1 = !a.1 ∧ b.2 = a.2, fun _ _ => True⟩

private def forgetTag : BoundedMorphism tagged cycle where
  toFun := Prod.fst
  atom_iff _ _ := Iff.rfl
  forth h := h.1
  back {w v} h := ⟨(v, w.2), ⟨h, rfl⟩, rfl⟩

-- The target's alternating path lifts from the chosen start, with the same number of edges.
example : ∃ xs : List (Bool × Bool), List.IsChain tagged.rel ((false, true) :: xs) ∧
    xs.map forgetTag = [true, false, true] ∧ xs.length = 3 := by
  have hp : List.IsChain cycle.rel [false, true, false, true] :=
    List.isChain_cons_cons.mpr ⟨rfl, List.isChain_cons_cons.mpr
      ⟨rfl, List.isChain_cons_cons.mpr ⟨rfl, List.isChain_singleton true⟩⟩⟩
  obtain ⟨xs, hx, hm⟩ := forgetTag.exists_lift_chain (false, true) [true, false, true] hp
  refine ⟨xs, hx, hm, ?_⟩
  simpa only [List.length_map, List.length_cons, List.length_nil] using congrArg List.length hm

-- Changing the start makes the same first target edge impossible.
example : ¬ ∃ xs : List (Bool × Bool), List.IsChain tagged.rel ((true, false) :: xs) ∧
    xs.map forgetTag = [true] := by
  intro h
  have hp := (forgetTag.isChain_cons_iff_exists_lift (true, false) [true]).mpr h
  exact Bool.noConfusion (List.isChain_cons_cons.mp hp).1

-- The length-zero path ends at the selected starting world.
example : ∃ (xs : List (Bool × Bool)) (z : Bool × Bool),
    List.IsChain tagged.rel ((false, true) :: xs) ∧ xs.map forgetTag = [] ∧
      ((false, true) :: xs).getLast? = some z ∧ forgetTag z = false :=
  forgetTag.exists_lift_chain_ending (false, true) [] (List.isChain_singleton false) rfl
