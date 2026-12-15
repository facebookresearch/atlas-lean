/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.BoundedMorphismCoequalizer

namespace Cslib.Modal.BoundedMorphism

private def loops {X : Type} (start : X) : KripkeModel X Bool :=
  ⟨⟨start⟩, Eq, fun _ _ ↦ False⟩

private def loopMap {X Y : Type} {start : X} {target : Y} (map : X → Y) :
    BoundedMorphism (loops start) (loops target) where
  toFun := map
  atom_iff _ _ := Iff.rfl
  forth := congrArg map
  back := fun {x _} same ↦ ⟨x, rfl, same⟩

private def first : BoundedMorphism (loops false) (loops (0 : Fin 4)) :=
  loopMap fun b ↦ if b then 1 else 0

private def second : BoundedMorphism (loops false) (loops (0 : Fin 4)) :=
  loopMap fun b ↦ if b then 2 else 1

-- The generators relate 0 to 1 and 1 to 2. Transitivity is needed for 0 to 2.
private theorem class02 : first.coequalizerClass second 0 = first.coequalizerClass second 2 :=
  (first.coequalizerClass_paired second false).trans (first.coequalizerClass_paired second true)

-- The loop witnessed by 0 lifts when we choose the representative 2 instead.
example : ∃ y, (loops (0 : Fin 4)).rel 2 y ∧
    first.coequalizerProjection second y = first.coequalizerClass second 0 := by
  have edge := (first.coequalizerProjection second).forth (show (loops (0 : Fin 4)).rel 0 0 from rfl)
  apply (first.coequalizerProjection second).back
  simpa only [coequalizerProjection_apply, ← class02] using edge

private def markThree : BoundedMorphism (loops (0 : Fin 4)) (loops false) :=
  loopMap fun x ↦ x.val == 3

private theorem markThree_coequalizes : markThree.comp first = markThree.comp second := by
  apply BoundedMorphism.ext
  intro b
  cases b <;> rfl

example : first.coequalizerClass second 0 ≠ first.coequalizerClass second 3 := by
  intro same
  have e := congrArg (first.coequalizerDescend second markThree markThree_coequalizes) same
  rw [coequalizerDescend_class, coequalizerDescend_class] at e
  change false = true at e
  cases e

end Cslib.Modal.BoundedMorphism
