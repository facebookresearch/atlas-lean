/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovTruncation
public import Mathlib.CategoryTheory.Filtration.Basic
import Mathlib.Tactic

/-!
# The original truncation-image filtration on right-derived homology

In degree `n`, take the image of the actual map
`Hⁿ(R⁺F(τ^{<q}X)) → Hⁿ(R⁺F(X))` for every integer cutoff `q`.
The native upper-truncation maps form a diagram in the over category;
the native image functor turns it into a filtration of the original target.

An original lower bound `a` gives zero levels for `q ≤ a`, and the native
truncation comparison gives the full target for `n < q`. Original input
maps induce filtered morphisms with their actual derived-homology map as
underlying morphism. No page-infinity or graded-piece comparison is assumed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits ComposableArrows

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- The original truncation maps form a diagram over the original
degree-n homology of the actual right-derived functor. -/
def nativeRightDerivedPostnikovTruncLTOverFunctor
    (X : DerivedCategory.Plus C) (n : ℤ) :
    ℤ ⥤ Over ((DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj X)) where
  obj q := Over.mk (nativeRightDerivedPostnikovTruncLTMap F X q n)
  map {q q'} f := Over.homMk
    ((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n).map
      (((DerivedCategory.Plus.TStructure.t (C := C)).natTransTruncLTOfLE
        q q' (leOfHom f)).app X)) (by
          change (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n).map
            (((DerivedCategory.Plus.TStructure.t (C := C)).natTransTruncLTOfLE
              q q' (leOfHom f)).app X) ≫
            (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n).map
              (((DerivedCategory.Plus.TStructure.t (C := C)).truncLTι q').app X) = _
          rw [← Functor.map_comp,
            (DerivedCategory.Plus.TStructure.t (C := C)).natTransTruncLTOfLE_ι_app])
  map_id q := by
    apply Over.OverMorphism.ext
    change (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n).map
      (((DerivedCategory.Plus.TStructure.t (C := C)).natTransTruncLTOfLE
        q q le_rfl).app X) = 𝟙 _
    rw [(DerivedCategory.Plus.TStructure.t (C := C)).natTransTruncLTOfLE_refl]
    exact (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n).map_id _
  map_comp {q q' q''} f g := by
    apply Over.OverMorphism.ext
    change (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n).map
      (((DerivedCategory.Plus.TStructure.t (C := C)).natTransTruncLTOfLE
        q q'' (leOfHom (f ≫ g))).app X) =
      (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n).map
        (((DerivedCategory.Plus.TStructure.t (C := C)).natTransTruncLTOfLE
          q q' (leOfHom f)).app X) ≫
      (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n).map
        (((DerivedCategory.Plus.TStructure.t (C := C)).natTransTruncLTOfLE
          q' q'' (leOfHom g)).app X)
    rw [← Functor.map_comp]
    congr 1
    exact (congr_app ((DerivedCategory.Plus.TStructure.t (C := C)).natTransTruncLTOfLE_trans
      q q' q'' (leOfHom f) (leOfHom g)) X).symm

/-- The native image functor gives the actual filtration of original
right-derived homology by its native upper truncations. -/
def nativeRightDerivedPostnikovFilteredObject
    (X : DerivedCategory.Plus C) (n : ℤ) : FilteredObject D ℤ where
  X := (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj X)
  filtration.toMonoOver := nativeRightDerivedPostnikovTruncLTOverFunctor F X n ⋙ MonoOver.image

/-- Each level is the actual categorical image of the original
truncation comparison. -/
@[simp]
theorem nativeRightDerivedPostnikovFilteredObject_obj
    (X : DerivedCategory.Plus C) (n q : ℤ) :
    (nativeRightDerivedPostnikovFilteredObject F X n).filtration.obj q =
      image (nativeRightDerivedPostnikovTruncLTMap F X q n) := rfl

/-- The inclusion is the original categorical image inclusion. -/
@[simp]
theorem nativeRightDerivedPostnikovFilteredObject_ι
    (X : DerivedCategory.Plus C) (n q : ℤ) :
    (nativeRightDerivedPostnikovFilteredObject F X n).filtration.ι.app q =
      image.ι (nativeRightDerivedPostnikovTruncLTMap F X q n) := rfl

/-- An original input map gives the native commutative square between
the two actual truncation comparisons. -/
def nativeRightDerivedPostnikovTruncLTSquare
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (q n : ℤ) :
    Arrow.mk (nativeRightDerivedPostnikovTruncLTMap F X q n) ⟶
      Arrow.mk (nativeRightDerivedPostnikovTruncLTMap F Y q n) :=
  Arrow.homMk
    ((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n).map
      (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT q).map f))
    ((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n).map f)
    (nativeRightDerivedPostnikovTruncLTMap_naturality F f q n)

/-- The actual image map is induced by the original native square. -/
def nativeRightDerivedPostnikovFilteredMap
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (n : ℤ) :
    nativeRightDerivedPostnikovFilteredObject F X n ⟶
      nativeRightDerivedPostnikovFilteredObject F Y n :=
  FilteredObject.homMk
    ((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n).map f)
    (fun q => image.map (nativeRightDerivedPostnikovTruncLTSquare F f q n))
    (fun q => image.map_ι (nativeRightDerivedPostnikovTruncLTSquare F f q n))

/-- The filtered morphism retains the actual derived-homology map. -/
@[simp]
theorem nativeRightDerivedPostnikovFilteredMap_hom
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (n : ℤ) :
    (nativeRightDerivedPostnikovFilteredMap F f n).hom =
      (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f) := rfl

/-- Every level retains the native image map of the original square. -/
@[simp]
theorem nativeRightDerivedPostnikovFilteredMap_app
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (n q : ℤ) :
    (nativeRightDerivedPostnikovFilteredMap F f n).natTrans.app q =
      image.map (nativeRightDerivedPostnikovTruncLTSquare F f q n) := rfl

/-- The original derived homology targets and their actual image
filtrations form a functor. -/
def nativeRightDerivedPostnikovFilteredFunctor (n : ℤ) :
    DerivedCategory.Plus C ⥤ FilteredObject D ℤ where
  obj X := nativeRightDerivedPostnikovFilteredObject F X n
  map f := nativeRightDerivedPostnikovFilteredMap F f n
  map_id X := by
    apply FilteredObject.hom_ext
    exact (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n).map_id X
  map_comp f g := by
    apply FilteredObject.hom_ext
    exact (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n).map_comp f g

/-- The original lower bound makes every level at or below it zero. -/
theorem nativeRightDerivedPostnikovFilteredObject_isZero
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (n q : ℤ) (hqa : q ≤ a) :
    IsZero ((nativeRightDerivedPostnikovFilteredObject F X n).filtration.obj q) :=
  IsZero.of_epi (factorThruImage (nativeRightDerivedPostnikovTruncLTMap F X q n))
    (nativeRightDerivedPostnikovTruncLT_isZero F X a q n hqa)

/-- Above the original total degree, the actual image inclusion is an
isomorphism onto the whole original right-derived homology target. -/
theorem nativeRightDerivedPostnikovFilteredObject_ι_isIso
    (X : DerivedCategory.Plus C) (n q : ℤ) (hnq : n < q) :
    IsIso ((nativeRightDerivedPostnikovFilteredObject F X n).filtration.ι.app q) := by
  letI := nativeRightDerivedPostnikovTruncLTMap_isIso F X q n hnq
  letI := epi_image_of_epi (nativeRightDerivedPostnikovTruncLTMap F X q n)
  exact isIso_of_mono_of_epi (image.ι (nativeRightDerivedPostnikovTruncLTMap F X q n))

/-- The full-level comparison has exactly the original image inclusion
as its hom, so it preserves the original target and cutoff. -/
def nativeRightDerivedPostnikovFilteredObjectFullIso
    (X : DerivedCategory.Plus C) (n q : ℤ) (hnq : n < q) :
    (nativeRightDerivedPostnikovFilteredObject F X n).filtration.obj q ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj X) := by
  letI := nativeRightDerivedPostnikovFilteredObject_ι_isIso F X n q hnq
  exact asIso ((nativeRightDerivedPostnikovFilteredObject F X n).filtration.ι.app q)

/-- Full-level comparisons retain original input-map compatibility. -/
@[reassoc]
theorem nativeRightDerivedPostnikovFilteredObjectFullIso_naturality
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (n q : ℤ) (hnq : n < q) :
    (nativeRightDerivedPostnikovFilteredMap F f n).natTrans.app q ≫
        (nativeRightDerivedPostnikovFilteredObjectFullIso F Y n q hnq).hom =
      (nativeRightDerivedPostnikovFilteredObjectFullIso F X n q hnq).hom ≫
        (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f) :=
  (nativeRightDerivedPostnikovFilteredMap F f n).comm q

end CategoryTheory.Functor
