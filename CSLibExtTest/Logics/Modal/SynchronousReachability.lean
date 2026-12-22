/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.SynchronousReachability

open Cslib.Modal.SynchronousReachability

private def oneEdge (x y : Bool) : Prop := x = false ∧ y = true
private def nextNat (x y : ℕ) : Prop := x + 1 = y

-- Both coordinates can reach their endpoints, but the left walk takes one step and the right two.
example : Relation.ReflTransGen oneEdge false true ∧
    Relation.ReflTransGen nextNat 0 2 ∧
    ¬ Relation.ReflTransGen (syncRel oneEdge nextNat) (false, 0) (true, 2) := by
  refine ⟨.single ⟨rfl, rfl⟩,
    (Relation.ReflTransGen.single (show nextNat 0 1 from rfl)).tail rfl, ?_⟩
  intro h
  obtain ⟨n, hl, hr⟩ := (reflTransGen_syncRel_iff oneEdge nextNat _ _).mp h
  cases n with
  | zero => exact Bool.noConfusion hl
  | succ n =>
    obtain ⟨b, hb, hbTrue⟩ := hl
    obtain rfl := hbTrue.1
    cases n with
    | zero =>
      obtain ⟨k, hk, hstep⟩ := hr
      change 0 = k at hk
      subst k
      exact (by decide : (1 : ℕ) ≠ 2) hstep
    | succ n =>
      obtain ⟨_, _, bad⟩ := hb
      exact Bool.noConfusion bad.2

private def edgeThenWait (_ y : Bool) : Prop := y = true
private def nextOrWaitAtTwo (x y : ℕ) : Prop := nextNat x y ∨ (x = 2 ∧ y = 2)

-- The shorter walk can wait at its endpoint. Even the starting vertices need not have loops.
example : Relation.ReflTransGen (syncRel edgeThenWait nextOrWaitAtTwo) (false, 0) (true, 2) := by
  apply (reflTransGen_syncRel_iff_of_end_loops edgeThenWait nextOrWaitAtTwo (false, 0)
    (true, 2) rfl (Or.inr ⟨rfl, rfl⟩)).mpr
  have first : nextOrWaitAtTwo 0 1 := Or.inl rfl
  exact ⟨.single rfl, (Relation.ReflTransGen.single first).tail (Or.inl rfl)⟩
