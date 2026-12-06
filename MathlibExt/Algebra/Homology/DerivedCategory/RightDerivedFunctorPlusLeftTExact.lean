/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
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

For an additive functor between abelian categories whose source has enough
injectives, `R⁺F` sends `D^{≥n}` into `D^{≥n}` for every integer `n`.
An injective model with that lower bound computes the derived image.

## References

* C. Weibel, *An Introduction to Homological Algebra* (1994), Chapter 10,
  "The Derived Category".
* The Stacks Project, "Derived Categories", revision
  `a04446e57ec1fbc252a871afcec7752fb2807b14`.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- `R⁺F` sends complexes whose cohomology vanishes below `n` to complexes
with the same vanishing bound. -/
theorem rightDerivedFunctorPlus_obj_isGE (X : DerivedCategory.Plus C) (n : ℤ)
    [X.IsGE n] : (F.rightDerivedFunctorPlus.obj X).IsGE n := by
  obtain ⟨L, hL, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso X n
  haveI := hL
  let I := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  haveI hFI : (F.mapCochainComplexPlus.obj I).obj.IsStrictlyGE n := by
    dsimp [I, Functor.mapCochainComplexPlus]
    infer_instance
  haveI hQFI : (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj I)).IsGE n := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    change (DerivedCategory.Q.obj (F.mapCochainComplexPlus.obj I).obj).IsGE n
    infer_instance
  haveI hunit : IsIso (F.rightDerivedFunctorPlusUnit.app I) := by
    dsimp only [I]
    infer_instance
  haveI hUnitSource : DerivedCategory.Plus.TStructure.t.IsGE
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
  haveI := F.rightDerivedFunctorPlus_obj_isGE X n
  exact DerivedCategory.Plus.isZero_homology_of_isGE _ n i hi

end CategoryTheory.Functor
