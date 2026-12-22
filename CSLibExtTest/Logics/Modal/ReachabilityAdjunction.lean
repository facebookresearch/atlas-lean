/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ReachabilityAdjunction

open Cslib.Modal
open Relation

private def chainModel : KripkeModel Nat Unit where
  nonempty_world := ⟨0⟩
  rel x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
  valuation _ _ := False

private theorem twoEdges : ReflTransGen chainModel.rel 0 2 := by
  have first : chainModel.rel 0 1 := Or.inl ⟨rfl, rfl⟩
  have second : chainModel.rel 1 2 := Or.inr ⟨rfl, rfl⟩
  exact (ReflTransGen.single first).tail second

example : 2 ∈ chainModel.reachableImage ({0} : Set Nat) := ⟨0, rfl, twoEdges⟩

-- Both the seed and its immediate successor pass the constraint; the second successor fails it.
example : 0 ∉ chainModel.reachableBox {n : Nat | n < 2} := by
  intro safe
  exact (Nat.lt_irrefl 2) (safe 2 twoEdges)

private theorem terminalClosed : chainModel.SuccessorClosed ({2} : Set Nat) := by
  intro x y hx edge
  have eq : x = 2 := hx
  subst x
  rcases edge with h | h <;> omega

-- A terminal world passes the box precisely when it is itself permitted.
example : chainModel.reachableBox ({2} : Set Nat) = {2} :=
  (chainModel.reachableBox_eq_self_iff {2}).mpr terminalClosed

example : 2 ∉ chainModel.reachableBox (∅ : Set Nat) :=
  fun h => chainModel.reachableBox_subset ∅ h
