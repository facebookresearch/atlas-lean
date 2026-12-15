/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovCoefficient
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovFiltration
import Mathlib.Tactic

/-!
# Actual coefficient maps of the native truncation-image filtration

The native derived coefficient transformation commutes with every
original upper-truncation inclusion. Its image maps therefore give a
filtered morphism on the original right-derived homology target.
The filtered morphisms preserve identity and composition and are natural
in the original input. Full-level and finite-truncation comparisons
retain the original derived coefficient map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

/-- The actual derived coefficient map gives the original commutative
square between native upper-truncation homology maps. -/
def nativeRightDerivedPostnikovCoefficientTruncLTSquare
    (X : DerivedCategory.Plus C) (q n : ℤ) :
    Arrow.mk (nativeRightDerivedPostnikovTruncLTMap F X q n) ⟶
      Arrow.mk (nativeRightDerivedPostnikovTruncLTMap G X q n) :=
  Arrow.homMk
    ((DerivedCategory.Plus.homologyFunctor D n).map
      (α.rightDerivedFunctorPlus.app
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT q).obj X)))
    ((DerivedCategory.Plus.homologyFunctor D n).map (α.rightDerivedFunctorPlus.app X))
    (by
      simpa only [nativeRightDerivedPostnikovTruncLTMap, ← Functor.map_comp] using
        congrArg (DerivedCategory.Plus.homologyFunctor D n).map
          (α.rightDerivedFunctorPlus.naturality
            (((DerivedCategory.Plus.TStructure.t (C := C)).truncLTι q).app X)).symm)

/-- The actual coefficient square induces the native filtered morphism
of the original truncation-image filtration. -/
def nativeRightDerivedPostnikovFilteredCoefficient
    (X : DerivedCategory.Plus C) (n : ℤ) :
    nativeRightDerivedPostnikovFilteredObject F X n ⟶
      nativeRightDerivedPostnikovFilteredObject G X n :=
  FilteredObject.homMk
    ((DerivedCategory.Plus.homologyFunctor D n).map (α.rightDerivedFunctorPlus.app X))
    (fun q => image.map (nativeRightDerivedPostnikovCoefficientTruncLTSquare α X q n))
    (fun q => image.map_ι (nativeRightDerivedPostnikovCoefficientTruncLTSquare α X q n))

/-- The filtered coefficient map retains the original derived-homology
map on the underlying object. -/
@[simp]
theorem nativeRightDerivedPostnikovFilteredCoefficient_hom
    (X : DerivedCategory.Plus C) (n : ℤ) :
    (nativeRightDerivedPostnikovFilteredCoefficient α X n).hom =
      (DerivedCategory.Plus.homologyFunctor D n).map (α.rightDerivedFunctorPlus.app X) := rfl

/-- Every filtration level is the image map of the actual coefficient square. -/
@[simp]
theorem nativeRightDerivedPostnikovFilteredCoefficient_app
    (X : DerivedCategory.Plus C) (n q : ℤ) :
    (nativeRightDerivedPostnikovFilteredCoefficient α X n).natTrans.app q =
      image.map (nativeRightDerivedPostnikovCoefficientTruncLTSquare α X q n) := rfl

/-- The original coefficient identity is the identity filtered morphism. -/
@[simp]
theorem nativeRightDerivedPostnikovFilteredCoefficient_id
    (X : DerivedCategory.Plus C) (n : ℤ) :
    nativeRightDerivedPostnikovFilteredCoefficient (𝟙 F) X n =
      𝟙 (nativeRightDerivedPostnikovFilteredObject F X n) := by
  apply FilteredObject.hom_ext
  simp only [nativeRightDerivedPostnikovFilteredCoefficient_hom,
    NatTrans.rightDerivedFunctorPlus_id, NatTrans.id_app, Functor.map_id,
    FilteredObject.id_hom]

variable {K : C ⥤ D} [K.Additive] (β : G ⟶ K)

/-- The original coefficient composition is the composition of the
actual filtered morphisms. -/
@[reassoc]
theorem nativeRightDerivedPostnikovFilteredCoefficient_comp
    (X : DerivedCategory.Plus C) (n : ℤ) :
    nativeRightDerivedPostnikovFilteredCoefficient (α ≫ β) X n =
      nativeRightDerivedPostnikovFilteredCoefficient α X n ≫
        nativeRightDerivedPostnikovFilteredCoefficient β X n := by
  apply FilteredObject.hom_ext
  simp only [nativeRightDerivedPostnikovFilteredCoefficient_hom,
    NatTrans.rightDerivedFunctorPlus_comp, NatTrans.comp_app, Functor.map_comp,
    FilteredObject.comp_hom]

/-- Coefficient and original-input maps commute on the actual filtered
right-derived homology objects. -/
@[reassoc]
theorem nativeRightDerivedPostnikovFilteredCoefficient_naturality
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (n : ℤ) :
    nativeRightDerivedPostnikovFilteredMap F f n ≫
        nativeRightDerivedPostnikovFilteredCoefficient α Y n =
      nativeRightDerivedPostnikovFilteredCoefficient α X n ≫
        nativeRightDerivedPostnikovFilteredMap G f n := by
  apply FilteredObject.hom_ext
  simpa only [FilteredObject.comp_hom, nativeRightDerivedPostnikovFilteredMap_hom,
    nativeRightDerivedPostnikovFilteredCoefficient_hom, ← Functor.map_comp] using
    congrArg (DerivedCategory.Plus.homologyFunctor D n).map (α.rightDerivedFunctorPlus.naturality f)

/-- The actual coefficient maps form a natural transformation of the
original filtered-object functors. -/
def nativeRightDerivedPostnikovFilteredCoefficientNatTrans (n : ℤ) :
    nativeRightDerivedPostnikovFilteredFunctor F n ⟶
      nativeRightDerivedPostnikovFilteredFunctor G n where
  app X := nativeRightDerivedPostnikovFilteredCoefficient α X n
  naturality f := nativeRightDerivedPostnikovFilteredCoefficient_naturality α f n

/-- The original filtered coefficient family retains identity. -/
@[simp]
theorem nativeRightDerivedPostnikovFilteredCoefficientNatTrans_id (n : ℤ) :
    nativeRightDerivedPostnikovFilteredCoefficientNatTrans (𝟙 F) n =
      𝟙 (nativeRightDerivedPostnikovFilteredFunctor F n) := by
  apply NatTrans.ext
  funext X
  exact nativeRightDerivedPostnikovFilteredCoefficient_id X n

/-- The original filtered coefficient family retains composition. -/
@[reassoc]
theorem nativeRightDerivedPostnikovFilteredCoefficientNatTrans_comp (n : ℤ) :
    nativeRightDerivedPostnikovFilteredCoefficientNatTrans (α ≫ β) n =
      nativeRightDerivedPostnikovFilteredCoefficientNatTrans α n ≫
        nativeRightDerivedPostnikovFilteredCoefficientNatTrans β n := by
  apply NatTrans.ext
  funext X
  exact nativeRightDerivedPostnikovFilteredCoefficient_comp α β X n

/-- The earned finite upper-truncation comparison retains the original
derived coefficient transformation at both endpoints. -/
@[reassoc]
theorem nativeRightDerivedPostnikovTruncLTIso_coefficient
    (X : DerivedCategory.Plus C) (q n : ℤ) (hnq : n < q) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (α.rightDerivedFunctorPlus.app
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncLT q).obj X)) ≫
        (nativeRightDerivedPostnikovTruncLTIso G X q n hnq).hom =
      (nativeRightDerivedPostnikovTruncLTIso F X q n hnq).hom ≫
        (DerivedCategory.Plus.homologyFunctor D n).map (α.rightDerivedFunctorPlus.app X) :=
  (nativeRightDerivedPostnikovCoefficientTruncLTSquare α X q n).w

/-- The full image-level comparison retains the original coefficient
map on the actual right-derived homology target. -/
@[reassoc]
theorem nativeRightDerivedPostnikovFilteredObjectFullIso_coefficient
    (X : DerivedCategory.Plus C) (n q : ℤ) (hnq : n < q) :
    (nativeRightDerivedPostnikovFilteredCoefficient α X n).natTrans.app q ≫
        (nativeRightDerivedPostnikovFilteredObjectFullIso G X n q hnq).hom =
      (nativeRightDerivedPostnikovFilteredObjectFullIso F X n q hnq).hom ≫
        (DerivedCategory.Plus.homologyFunctor D n).map (α.rightDerivedFunctorPlus.app X) :=
  (nativeRightDerivedPostnikovFilteredCoefficient α X n).comm q

end CategoryTheory.Functor
