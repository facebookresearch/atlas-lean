/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.UniquePathLifting

open Cslib.Modal

private def loop : KripkeModel Unit Unit := ⟨⟨()⟩, fun _ _ => True, fun _ _ => False⟩
private def cycle : KripkeModel Bool Unit := ⟨⟨false⟩, fun x y => y = !x, fun _ _ => False⟩
private def cycleMap : BoundedMorphism cycle loop where
  toFun _ := ()
  atom_iff _ _ := Iff.rfl
  forth _ := trivial
  back := by
    intro x y _
    exact ⟨!x, rfl, Subsingleton.elim _ _⟩

-- The map identifies both worlds, but its lift from a specified world is unique.
example : (¬ Function.Injective cycleMap) ∧
    ∃! p : ℕ → Bool, p 0 = false ∧ cycle.IsInfinitePath p ∧ ∀ n, cycleMap (p n) = () := by
  refine ⟨?_, cycleMap.existsUnique_infinitePath_lift ?_ (fun _ => ()) (fun _ => trivial) false rfl⟩
  · intro h
    exact Bool.noConfusion (h (show cycleMap false = cycleMap true from rfl))
  · intro x y z hy hz _
    exact hy.trans hz.symm

private def complete : KripkeModel Bool Unit := ⟨⟨false⟩, fun _ _ => True, fun _ _ => False⟩
private def completeMap : BoundedMorphism complete loop where
  toFun _ := ()
  atom_iff _ _ := Iff.rfl
  forth _ := trivial
  back := by
    intro _ y _
    exact ⟨false, trivial, Subsingleton.elim _ _⟩

-- Ordinary boundedness permits two different lifts of the same path from the same start.
example : ¬ ∃! p : ℕ → Bool,
    p 0 = false ∧ complete.IsInfinitePath p ∧ ∀ n, completeMap (p n) = () := by
  intro h
  have eq : (fun _ : ℕ => false) = (fun n : ℕ => n != 0) :=
    h.unique ⟨rfl, fun _ => trivial, fun _ => rfl⟩ ⟨rfl, fun _ => trivial, fun _ => rfl⟩
  exact Bool.noConfusion (congrFun eq 1)
