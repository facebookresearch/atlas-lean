/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.GradedSuccessorLifting

namespace Cslib.Modal

private def base : KripkeModel Bool Unit := ⟨⟨false⟩, fun _ _ ↦ True, fun _ _ ↦ False⟩

private def layered : KripkeModel (Bool × Bool) Unit :=
  ⟨⟨(false, false)⟩, fun x y ↦ y.2 = x.2, fun _ _ ↦ False⟩

private def projection : BoundedMorphism layered base where
  toFun := Prod.fst
  atom_iff := fun _ _ ↦ Iff.rfl
  forth := fun _ ↦ trivial
  back := fun {x v} _ ↦ ⟨(v, x.2), rfl, rfl⟩

private theorem distinct_lifts (x y z : Bool × Bool) (hy : layered.rel x y)
    (hz : layered.rel x z) (eq : projection y = projection z) : y = z :=
  Prod.ext eq (hy.trans hz.symm)

-- The map is not globally injective, but both successors in a layer are counted.
example : layered.HasAtLeastSuccessors (false, true) (fun _ ↦ True) 2 := by
  apply (projection.hasAtLeastSuccessors_iff (false, true) (fun _ ↦ True) 2
    (distinct_lifts _)).mpr
  exact (base.hasAtLeastSuccessors_two_iff _ _).mpr
    ⟨false, true, trivial, trivial, trivial, trivial, by decide⟩

private def connected : KripkeModel (Bool × Bool) Unit :=
  ⟨⟨(false, false)⟩, fun _ _ ↦ True, fun _ _ ↦ False⟩

private def collapse : BoundedMorphism connected base where
  toFun := Prod.fst
  atom_iff := fun _ _ ↦ Iff.rfl
  forth := fun _ ↦ trivial
  back := fun {_x v} _ ↦ ⟨(v, false), trivial, rfl⟩

-- With cross-layer edges, distinct successors over one world are collapsed.
example : connected.HasAtLeastSuccessors (false, false) (fun y ↦ collapse y = true) 2 ∧
    ¬ base.HasAtLeastSuccessors (collapse (false, false)) (fun v ↦ v = true) 2 := by
  refine ⟨(connected.hasAtLeastSuccessors_two_iff _ _).mpr ?_, ?_⟩
  · exact ⟨(true, false), (true, true), trivial, rfl, trivial, rfl, by decide⟩
  · intro h
    obtain ⟨_, _, _, b, _, c, ne⟩ := (base.hasAtLeastSuccessors_two_iff _ _).mp h
    exact ne (b.trans c.symm)

end Cslib.Modal
