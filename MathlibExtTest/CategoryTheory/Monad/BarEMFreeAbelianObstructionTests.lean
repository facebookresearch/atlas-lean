/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarEMFreeAbelianObstruction

/-! The augmentation distinguishes the two generators, but its carrier section is not additive. -/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite SimplicialObject.Augmented

namespace BarEMFreeAbelianObstructionTest

private abbrev R := ZMod 2
private abbrev T := AddCommGrpCat.adj.toMonad
local notation "A₂" =>
  Functor.obj (comparison AddCommGrpCat.adj) (AddCommGrpCat.of (ZMod 2))
private abbrev bar := emEvaluatedAugmented A₂
private abbrev ε := bar.hom.app (op (SimplexCategory.mk 0))

-- Use the original augmentation and the native algebra unit, not the obstruction theorem.
private lemma augmentation_unit (x : R) : ε.f ((T.η.app R) x) = x := by
  have h : ε.f = (A₂).a :=
    (whiskeringObj_obj_hom_app_mk T.forget bar 0).symm.trans (emLiteralAugmented_hom_zero A₂)
  rw [h]
  exact ConcreteCategory.congr_hom (A₂).unit x

private lemma unit_read (x : R) : (T.η.app R) x = FreeAbelianGroup.of x := by
  rfl

private lemma augmentation_generator (x : R) : ε.f (FreeAbelianGroup.of x) = x :=
  (congrArg (fun z : FreeAbelianGroup R ↦ ε.f z) (unit_read x)).symm.trans (augmentation_unit x)

example : ε.f (FreeAbelianGroup.of (0 : R)) = (0 : R) ∧
    ε.f (FreeAbelianGroup.of (1 : R)) = (1 : R) :=
  ⟨augmentation_generator 0, augmentation_generator 1⟩

example : T.η.app R ≫ ε.f = 𝟙 (R : Type) := by
  apply ConcreteCategory.hom_ext
  intro x
  exact augmentation_unit x

example : (T.η.app R) (0 : R) ≠ (0 : FreeAbelianGroup R) := by
  intro h
  let count := FreeAbelianGroup.lift (fun _ : R ↦ (1 : ℤ))
  have eq : count (FreeAbelianGroup.of (0 : R)) = count 0 :=
    congrArg (fun z : FreeAbelianGroup R ↦ count z) ((unit_read 0).symm.trans h)
  rw [map_zero] at eq
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa only [count, FreeAbelianGroup.lift_apply_of] using eq)

example : ¬ Nonempty (RightExtraDegeneracy bar) := freeAbelianModTwo_no_rightExtraDegeneracy

end BarEMFreeAbelianObstructionTest
