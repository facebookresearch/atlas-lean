/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SpectralObject.NativePostnikovCoefficient
public import MathlibExt.Algebra.Homology.SpectralObject.NativePostnikovHeartCoefficient
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikov
import Mathlib.Tactic

/-!
# Coefficient naturality of actual right-derived Postnikov pages

The native derived transformation of an additive coefficient map acts
on every original Postnikov interval. Native shift compatibility gives
the actual spectral-object morphism and natural maps on every fixed page.
The maps preserve coefficient identity and composition, and their page-two
readers are the original derived-homology maps on the adjacent interval.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits ComposableArrows
open CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

/-- The original coefficient transformation induces a morphism between
the actual native right-derived Postnikov spectral objects. -/
def nativeRightDerivedPostnikovCoefficientMap (X : DerivedCategory.Plus C) :
    nativeRightDerivedPostnikovSpectralObject F X ⟶
      nativeRightDerivedPostnikovSpectralObject G X :=
  nativePostnikovCoefficientMap (DerivedCategory.Plus.TStructure.t (C := C))
    (DerivedCategory.Plus.homologyFunctor D 0) α.rightDerivedFunctorPlus X

/-- Each original interval retains the actual derived coefficient map. -/
@[simp]
theorem nativeRightDerivedPostnikovCoefficientMap_hom_app
    (X : DerivedCategory.Plus C) (n : ℤ) (S : ComposableArrows EInt 1) :
    ((nativeRightDerivedPostnikovCoefficientMap α X).hom n).app S =
      (DerivedCategory.Plus.homologyFunctor D n).map
        (α.rightDerivedFunctorPlus.app
          (nativePostnikovInterval (DerivedCategory.Plus.TStructure.t (C := C))
            X (S.obj 0) (S.obj 1))) := rfl

/-- The actual coefficient morphism is natural in the original
bounded-below derived input. -/
@[reassoc]
theorem nativeRightDerivedPostnikovCoefficientMap_naturality
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) :
    (nativeRightDerivedPostnikovSpectralObjectFunctor F).map f ≫
        nativeRightDerivedPostnikovCoefficientMap α Y =
      nativeRightDerivedPostnikovCoefficientMap α X ≫
        (nativeRightDerivedPostnikovSpectralObjectFunctor G).map f :=
  nativePostnikovCoefficientMap_naturality (DerivedCategory.Plus.TStructure.t (C := C))
    (DerivedCategory.Plus.homologyFunctor D 0) α.rightDerivedFunctorPlus f

/-- Actual coefficient maps form a natural transformation of the
original native right-derived spectral-object functors. -/
def nativeRightDerivedPostnikovCoefficientNatTrans :
    nativeRightDerivedPostnikovSpectralObjectFunctor F ⟶
      nativeRightDerivedPostnikovSpectralObjectFunctor G where
  app X := nativeRightDerivedPostnikovCoefficientMap α X
  naturality f := nativeRightDerivedPostnikovCoefficientMap_naturality α f

/-- The original identity coefficient is the identity spectral-object map. -/
@[simp]
theorem nativeRightDerivedPostnikovCoefficientMap_id (X : DerivedCategory.Plus C) :
    nativeRightDerivedPostnikovCoefficientMap (𝟙 F) X =
      𝟙 (nativeRightDerivedPostnikovSpectralObject F X) := by
  simp only [nativeRightDerivedPostnikovCoefficientMap, NatTrans.rightDerivedFunctorPlus_id,
    nativePostnikovCoefficientMap_id]

variable {K : C ⥤ D} [K.Additive] (β : G ⟶ K)

/-- The actual spectral-object maps retain original coefficient composition. -/
@[reassoc]
theorem nativeRightDerivedPostnikovCoefficientMap_comp (X : DerivedCategory.Plus C) :
    nativeRightDerivedPostnikovCoefficientMap (α ≫ β) X =
      nativeRightDerivedPostnikovCoefficientMap α X ≫
        nativeRightDerivedPostnikovCoefficientMap β X := by
  simp only [nativeRightDerivedPostnikovCoefficientMap, NatTrans.rightDerivedFunctorPlus_comp,
    nativePostnikovCoefficientMap_comp]

/-- The original coefficient family preserves identity. -/
@[simp]
theorem nativeRightDerivedPostnikovCoefficientNatTrans_id :
    nativeRightDerivedPostnikovCoefficientNatTrans (𝟙 F) =
      𝟙 (nativeRightDerivedPostnikovSpectralObjectFunctor F) := by
  apply NatTrans.ext
  funext X
  exact nativeRightDerivedPostnikovCoefficientMap_id X

/-- The original coefficient family preserves composition. -/
@[reassoc]
theorem nativeRightDerivedPostnikovCoefficientNatTrans_comp :
    nativeRightDerivedPostnikovCoefficientNatTrans (α ≫ β) =
      nativeRightDerivedPostnikovCoefficientNatTrans α ≫
        nativeRightDerivedPostnikovCoefficientNatTrans β := by
  apply NatTrans.ext
  funext X
  exact nativeRightDerivedPostnikovCoefficientMap_comp α β X

/-- Every fixed native page inherits the original derived coefficient
transformation through the existing page functor. -/
def nativeRightDerivedPostnikovCoefficientPageNatTrans (r : ℤ) (hr : 2 ≤ r) :
    nativeRightDerivedPostnikovPageFunctor F r hr ⟶
      nativeRightDerivedPostnikovPageFunctor G r hr :=
  Functor.whiskerRight (nativeRightDerivedPostnikovCoefficientNatTrans α)
    (Abelian.SpectralObject.spectralObjectPageFunctor
      Abelian.SpectralObject.coreE₂Cohomological r hr)

/-- Every fixed page retains the original coefficient identity. -/
@[simp]
theorem nativeRightDerivedPostnikovCoefficientPageNatTrans_id (r : ℤ) (hr : 2 ≤ r) :
    nativeRightDerivedPostnikovCoefficientPageNatTrans (𝟙 F) r hr =
      𝟙 (nativeRightDerivedPostnikovPageFunctor F r hr) := by
  simp only [nativeRightDerivedPostnikovCoefficientPageNatTrans,
    nativeRightDerivedPostnikovCoefficientNatTrans_id, Functor.whiskerRight_id]

/-- Every fixed page retains the original coefficient composition. -/
@[reassoc]
theorem nativeRightDerivedPostnikovCoefficientPageNatTrans_comp (r : ℤ) (hr : 2 ≤ r) :
    nativeRightDerivedPostnikovCoefficientPageNatTrans (α ≫ β) r hr =
      nativeRightDerivedPostnikovCoefficientPageNatTrans α r hr ≫
        nativeRightDerivedPostnikovCoefficientPageNatTrans β r hr := by
  simp only [nativeRightDerivedPostnikovCoefficientPageNatTrans,
    nativeRightDerivedPostnikovCoefficientNatTrans_comp, Functor.whiskerRight_comp]

unseal Abelian.SpectralObject.spectralSequence in
/-- The actual page-two coefficient map retains its original
adjacent-interval right-derived homology map. -/
@[reassoc]
theorem nativeRightDerivedPostnikovCoefficientPageTwoIntervalIso
    (X : DerivedCategory.Plus C) (p q : ℤ) :
    ((nativeRightDerivedPostnikovCoefficientPageNatTrans α 2 (by omega)).app X).f (p,q) ≫
        (nativeRightDerivedPostnikovPageTwoIntervalIso G X p q).hom =
      (nativeRightDerivedPostnikovPageTwoIntervalIso F X p q).hom ≫
        (DerivedCategory.Plus.homologyFunctor D (p+q)).map
          (α.rightDerivedFunctorPlus.app
            (nativePostnikovInterval (DerivedCategory.Plus.TStructure.t (C := C))
              X q (q+1))) :=
  nativePostnikovCoefficientPageTwoIntervalIso (DerivedCategory.Plus.TStructure.t (C := C))
    (DerivedCategory.Plus.homologyFunctor D 0) α.rightDerivedFunctorPlus X p q

unseal Abelian.SpectralObject.spectralSequence in
/-- The actual coefficient map retains the original native heart
piece and its integer shift in the page-two heart reader. -/
@[reassoc]
theorem nativeRightDerivedPostnikovCoefficientPageTwoHeartIso
    (X : DerivedCategory.Plus C) (p q : ℤ) :
    ((nativeRightDerivedPostnikovCoefficientPageNatTrans α 2 (by omega)).app X).f (p,q) ≫
        (nativeRightDerivedPostnikovPageTwoHeartIso G X p q).hom =
      (nativeRightDerivedPostnikovPageTwoHeartIso F X p q).hom ≫
        (DerivedCategory.Plus.homologyFunctor D p).map
          (α.rightDerivedFunctorPlus.app
            (nativePostnikovHeartPiece (DerivedCategory.Plus.TStructure.t (C := C)) X q).obj) :=
  nativePostnikovCoefficientPageTwoHeartIso (DerivedCategory.Plus.TStructure.t (C := C))
    (DerivedCategory.Plus.homologyFunctor D 0) α.rightDerivedFunctorPlus X p q

/-- The original derived coefficient transformation on the full interval
is precisely its homology map on the original input. -/
@[reassoc]
theorem nativeRightDerivedPostnikovCoefficientFullIntervalIso
    (X : DerivedCategory.Plus C) (n : ℤ) :
    ((nativeRightDerivedPostnikovCoefficientMap α X).hom n).app
        (mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≫
        (nativeRightDerivedPostnikovFullIntervalIso G X n).hom =
      (nativeRightDerivedPostnikovFullIntervalIso F X n).hom ≫
        (DerivedCategory.Plus.homologyFunctor D n).map (α.rightDerivedFunctorPlus.app X) := by
  simp only [nativeRightDerivedPostnikovFullIntervalIso, nativePostnikovFullIntervalIso,
    nativeRightDerivedPostnikovCoefficientMap_hom_app,
    Iso.refl_hom, Category.id_comp, Category.comp_id]

end CategoryTheory.Functor
