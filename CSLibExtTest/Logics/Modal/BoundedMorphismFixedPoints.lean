/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.BoundedMorphismFixedPoints

open Cslib.Modal Cslib.Modal.MuCalculus

private def source : KripkeModel Unit Unit where
  nonempty_world := ⟨()⟩
  rel _ _ := True
  valuation _ _ := False

private def target : KripkeModel Bool Unit where
  nonempty_world := ⟨false⟩
  rel w v := w = v
  valuation _ _ := False

private def includeFalse : BoundedMorphism source target where
  toFun _ := false
  atom_iff _ _ := Iff.rfl
  forth _ := rfl
  back h := ⟨(), trivial, h⟩

example : ¬ Function.Surjective includeFalse := by
  intro onto
  obtain ⟨_, h⟩ := onto true
  exact Bool.noConfusion h

private def env (_ : Nat) (w : Bool) : Prop := w = false

-- The free variable under `mu` is supplied by the environment, not by the binder.
example : sat source (fun n x => env n (includeFalse x))
    (.mu (.or (.var 1) (.dia (.var 0)))) () := by
  apply (sat_iff_of_boundedMorphism includeFalse _ env ()).mpr
  apply (sat_mu _ _ _ _).mpr
  intro P pre
  exact pre false (Or.inl rfl)

private def nested : MuFormula Unit := .nu (.and (.var 1) (.box (.mu (.var 1))))

-- The variable inside the inner `mu` refers to the outer `nu`, not to its own binder.
example : sat source (fun n x => env n (includeFalse x)) nested () := by
  apply (sat_iff_of_boundedMorphism includeFalse nested env ()).mpr
  unfold nested
  apply (sat_nu _ _ _ _).mpr
  refine ⟨fun v => v = false, ?_, rfl⟩
  intro v hv
  refine ⟨hv, ?_⟩
  intro u hstep P pre
  have stepEq : v = u := hstep
  exact pre u (stepEq.symm.trans hv)

-- The same formula need not hold under an unrelated source environment.
example : ¬ sat source (fun _ _ => False) nested () := by
  unfold nested
  rintro ⟨P, post, hw⟩
  exact (post () hw).1
