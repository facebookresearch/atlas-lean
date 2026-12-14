/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.BoundedMorphismPullback

open Cslib.Modal Cslib.Modal.BoundedMorphism

private def complete : KripkeModel Bool Unit :=
  ⟨⟨false⟩, fun _ _ => True, fun _ _ => True⟩

private def oneLoop : KripkeModel Unit Unit :=
  ⟨⟨()⟩, fun _ _ => True, fun _ _ => True⟩

private def collapse : BoundedMorphism complete oneLoop where
  toFun _ := ()
  atom_iff _ _ := Iff.rfl
  forth _ := trivial
  back {w v} _ := ⟨w, trivial, Subsingleton.elim () v⟩

private theorem pairsNonempty : Nonempty (FiberWorlds collapse collapse) :=
  ⟨⟨(false, false), rfl⟩⟩

private def mixedPair : FiberWorlds collapse collapse := ⟨(false, true), rfl⟩

-- The right projection preserves truth even at a pair whose coordinates differ.
example (φ : Formula Unit) :
    (fiberedModel collapse collapse pairsNonempty).Satisfies mixedPair φ ↔
      complete.Satisfies true φ :=
  (fiberedSnd collapse collapse pairsNonempty).satisfies_iff φ mixedPair

-- Both identity legs separately lift successors. No single Boolean lifts the mixed pair.
example : ¬ ∃ lift : BoundedMorphism complete (fiberedModel collapse collapse pairsNonempty),
    (∀ z, (lift z).val.1 = z) ∧ (∀ z, (lift z).val.2 = z) := by
  intro h
  have hj := (exists_fiberedLift_iff collapse collapse pairsNonempty
    (BoundedMorphism.id complete) (BoundedMorphism.id complete) (fun _ => rfl)).mp h
  obtain ⟨_, _, hl, hr⟩ := hj false mixedPair trivial trivial
  exact Bool.noConfusion (hl.symm.trans hr)
