/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Released under Apache 2.0 license.

The lower-bound argument is adapted from the proof of
`isGE_rightDerivedFunctorPlus_obj` in AxiomMath/Stacks,
`StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/Leray.lean`, revision
ea58435651f8d008abd1b5ec5e534e75a56957bb.
-/
/-
Portions of this file are adapted from:

`StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/Leray.lean`
(AxiomMath/Stacks, https://github.com/AxiomMath/Stacks,
revision ea58435651f8d008abd1b5ec5e534e75a56957bb):
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The source files carry no individual author or copyright notice.
Modification notice: retain the lower-bound argument through an injective model and its derived unit, using the stated independent category and localization universes.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact

/-!
# Left t-exactness of the bounded-below right-derived functor

An additive functor between abelian categories has a left t-exact bounded-below
right-derived functor whenever its source has enough injectives. The proof uses
an injective replacement with the same lower bound and the actual derived unit
on that replacement. No acyclicity or exactness of the original functor is needed.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- The native bounded-below right-derived functor preserves every lower
cohomological bound. -/
theorem rightDerivedFunctorPlus_obj_isGE (X : DerivedCategory.Plus C) (n : ℤ)
    [X.IsGE n] : (F.rightDerivedFunctorPlus.obj X).IsGE n := by
  obtain ⟨L, hL, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso X n
  letI := hL
  let I := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  letI hFI : (F.mapCochainComplexPlus.obj I).obj.IsStrictlyGE n := by
    dsimp [I, Functor.mapCochainComplexPlus]
    infer_instance
  letI hQFI : (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj I)).IsGE n := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    change (DerivedCategory.Q.obj (F.mapCochainComplexPlus.obj I).obj).IsGE n
    infer_instance
  letI hunit : IsIso (F.rightDerivedFunctorPlusUnit.app I) := by
    dsimp only [I]
    infer_instance
  letI hUnitSource : DerivedCategory.Plus.TStructure.t.IsGE
      ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).obj I) n := by
    change (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj I)).IsGE n
    exact hQFI
  exact DerivedCategory.Plus.TStructure.t.isGE_of_iso
    (asIso (F.rightDerivedFunctorPlusUnit.app I) ≪≫
      F.rightDerivedFunctorPlus.mapIso e) n

/-- The right-derived functor on bounded-below derived categories is left t-exact. -/
instance rightDerivedFunctorPlus_leftTExact :
    F.rightDerivedFunctorPlus.LeftTExact
      DerivedCategory.Plus.TStructure.t DerivedCategory.Plus.TStructure.t :=
  LeftTExact.mk _ _ _ (fun X _ ↦ F.rightDerivedFunctorPlus_obj_isGE X 0)

/-- The corresponding vanishing statement in any degree below the input bound. -/
theorem isZero_rightDerivedFunctorPlus_homology_of_lt (X : DerivedCategory.Plus C)
    (n i : ℤ) [X.IsGE n] (hi : i < n) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D i).obj
      (F.rightDerivedFunctorPlus.obj X)) := by
  letI := F.rightDerivedFunctorPlus_obj_isGE X n
  exact DerivedCategory.Plus.isZero_homology_of_isGE _ n i hi

end CategoryTheory.Functor
