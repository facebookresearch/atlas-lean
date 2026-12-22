/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.PathUnravelling

open Cslib.Modal

private def loopModel : KripkeModel Unit Unit :=
  ⟨⟨()⟩, fun _ _ => True, fun _ _ => True⟩

private def startPath : Σ w : Unit, loopModel.RootPath () w := ⟨(), .nil⟩
private def longerPath : Σ w : Unit, loopModel.RootPath () w := ⟨(), startPath.2.snoc trivial⟩

-- A new edge visits a longer history without changing the endpoint in the original model.
example : (loopModel.unravel ()).rel startPath longerPath ∧ startPath.1 = longerPath.1 :=
  ⟨⟨trivial, rfl⟩, rfl⟩

-- Unlike the edge in the original model, an edge in the unravelling cannot be a self-loop.
example (p : Σ w : Unit, loopModel.RootPath () w) : ¬ (loopModel.unravel ()).rel p p := by
  intro h
  exact Nat.succ_ne_self _ (KripkeModel.unravel_rel_length h).symm

-- Removing the literal self-loop does not remove the modal diamond witness at the root.
example : (loopModel.unravel ()).Satisfies startPath (Formula.atom ()).dia :=
  (loopModel.unravel_satisfies_iff () startPath _).mpr
    ((loopModel.satisfies_dia () _).mpr ⟨(), trivial, trivial⟩)
