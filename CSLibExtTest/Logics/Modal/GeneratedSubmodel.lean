/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.GeneratedSubmodel

open Cslib.Modal

private def oneEdgeFrame : KripkeModel (Fin 3) Unit :=
  ⟨⟨0⟩, fun w v => w = 0 ∧ v = 1, fun w _ => w = 1⟩

private def rootedWorld : {w : Fin 3 // w ∈ oneEdgeFrame.reachableWorlds 0} :=
  ⟨0, Relation.ReflTransGen.refl⟩

-- The generator retains the successor witnessing the diamond.
example : (oneEdgeFrame.generatedFrom 0).Satisfies rootedWorld (Formula.atom ()).dia := by
  apply (oneEdgeFrame.generatedFrom_satisfies_iff 0 rootedWorld _).mpr
  exact (oneEdgeFrame.satisfies_dia 0 _).mpr ⟨1, ⟨rfl, rfl⟩, rfl⟩

-- The isolated third world lies outside the generated model.
example : (2 : Fin 3) ∉ oneEdgeFrame.reachableWorlds 0 := by
  let S : Set (Fin 3) := {w | w = 0 ∨ w = 1}
  have hc : oneEdgeFrame.SuccessorClosed S := by
    intro w v _ h
    exact Or.inr h.2
  intro h
  have h₂ : (2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1 :=
    oneEdgeFrame.reachableWorlds_subset (S := S) (Or.inl rfl) hc h
  exact (by decide : ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1)) h₂

private def rootOnly : Set (Fin 3) := {0}
private theorem rootOnly_nonempty : rootOnly.Nonempty := ⟨0, rfl⟩

-- Dropping a successor can make a formerly false box true.
example : (oneEdgeFrame.restrictTo rootOnly rootOnly_nonempty).Satisfies ⟨0, rfl⟩ (.box .bot) := by
  intro v h
  have hv : v.val = 0 := v.property
  exact (by decide : (0 : Fin 3) ≠ 1) (hv.symm.trans h.2)

example : ¬ oneEdgeFrame.Satisfies 0 (.box .bot) := by
  intro h
  exact h 1 ⟨rfl, rfl⟩
