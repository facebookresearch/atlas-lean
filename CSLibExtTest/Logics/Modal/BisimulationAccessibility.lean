/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.BisimulationAccessibility

open Cslib.Modal

private def edge (x y : Bool) : Prop := x = false ∧ y = true

private def extendedEdge : Option Bool → Option Bool → Prop
  | some x, some y => edge x y
  | none, none => True
  | _, _ => False

private def small : KripkeModel Bool Unit := ⟨⟨false⟩, edge, fun _ _ => False⟩
private def large : KripkeModel (Option Bool) Unit := ⟨⟨none⟩, extendedEdge, fun _ _ => False⟩

private def relatedWorld (x : Option Bool) (y : Bool) : Prop := x = some y

private theorem matchBisimulation : Bisimulation large small relatedWorld where
  atom_iff _ _ := Iff.rfl
  forth := by
    intro w v w' h step
    change w = some v at h
    subst w
    cases w' with
    | none => exact False.elim step
    | some v' => exact ⟨v', step, rfl⟩
  back := by
    intro w v v' h step
    change w = some v at h
    subst w
    exact ⟨some v', step, rfl⟩

private theorem smallWellFounded : WellFounded (fun x y => small.rel y x) := by
  have sink : Acc (fun x y => small.rel y x) true :=
    Acc.intro true fun _ step => Bool.noConfusion step.1
  refine ⟨fun w => ?_⟩
  cases w with
  | true => exact sink
  | false =>
    refine Acc.intro false fun v step => ?_
    have hv : v = true := step.2
    subst v
    exact sink

-- The matched part is accessible even though the extra world has a self-loop.
example : Acc (fun x y => large.rel y x) (some false) :=
  (matchBisimulation.acc_successors_iff (w := some false) (v := false) rfl).mpr
    (smallWellFounded.apply false)

example : ¬ WellFounded (fun x y => large.rel y x) := by
  have noLoop (w : Option Bool) (hw : Acc (fun x y => large.rel y x) w) : w ≠ none := by
    induction hw with
    | intro w _ ih =>
      intro e
      subst w
      exact ih none trivial rfl
  intro wf
  exact noLoop none (wf.apply none) rfl
