/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalDerivedSecondPageMorphism
public import MathlibExt.Algebra.Homology.ProductTotalTailModelCoefficientSpectralSequence

/-!
# Canonical E2 readers for actual source-bicomplex and object-family diagrams

The source diagram uses the existing original full spectral-sequence functor.
An object-family diagram and its actual augmentation-compatible row maps give
a canonical comparison with the native ordinary derived-family diagram.
No expected comparison or diagram naturality square is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v uD vD uJ vJ

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  [HasProjectiveResolutions Cᵒᵖ]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {J : Type uJ} [Category.{vJ} J]
  (A : J ⥤ HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  (X : Jᵒᵖ ⥤ GradedObject ℤ C) (F : C ⥤ D) [F.Additive]
  [∀ j, (mapBicomplex F.op (A.obj j)).HasTotal (.down ℤ)]

local notation "rowC" i =>
  (HomologicalComplex₂.flipFunctor Cᵒᵖ (.down ℤ) (.down ℤ) ⋙
    ComplexShape.embeddingDownNatToInt.restrictionFunctor (HomologicalComplex Cᵒᵖ (.down ℤ)) ⋙
    (homologyFunctor Cᵒᵖ (.down ℤ) i).mapHomologicalComplex (.down ℕ))
local notation "AF" =>
  A ⋙ (F.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)

variable (R : ∀ (j : J) (q : ℤ), ProjectiveResolution (op (X.obj (op j) q)))
  (hR : ∀ (j : J) (q : ℤ), (R j q).complex = (rowC q).obj (A.obj j))
  (s : ∀ (j : J) (r : ℕ), Splitting ((A.obj j).flip.X (r : ℤ)))
  (hneg : ∀ (j : J) (i r : ℤ), r < 0 → IsZero (((A.obj j).X i).X r))
  (hπ : ∀ {j k : Jᵒᵖ} (f : j ⟶ k) (q : ℤ),
    ((eqToIso (hR (unop k) q)).hom ≫ (rowC q).map (A.map f.unop) ≫
        (eqToIso (hR (unop j) q)).inv).f 0 ≫ (R (unop j) q).π.f 0 =
      (R (unop k) q).π.f 0 ≫ (X.map f q).op)

/-- The existing original sequence diagram, evaluated at page two and forgotten
into graded objects. -/
def productTotalSourceSecondPageFamilyDiagram : Jᵒᵖ ⥤ GradedObject (ℤ × ℤ) D :=
  productTotalOriginalCoefficientSpectralSequenceFunctor AF ⋙ SpectralSequence.pageFunctor D
      (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 2 (by omega) ⋙
    forget D (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ))

/-- The actual source and object-family diagrams have their canonical ordinary E2 comparison. -/
include hπ in
def productTotalSourceOrdinarySecondE2FamilyNatIso :
    productTotalSourceSecondPageFamilyDiagram A F ≅ X ⋙ F.rightDerivedSecondFamilyFunctor :=
  NatIso.ofComponents
    (fun j => productTotalOrdinarySecondE2FamilyIso (A.obj (unop j)) F
      (X.obj j) (R (unop j)) (hR (unop j)) (s (unop j)) (hneg (unop j)))
    (fun {j k} f => productTotalOrdinarySecondE2FamilyIso_morphism
      (A.obj (unop j)) (A.obj (unop k)) (X.obj j) (X.obj k)
      (R (unop j)) (R (unop k)) (hR (unop j)) (hR (unop k))
      (s (unop j)) (s (unop k)) (X.map f) (A.map f.unop) (fun q => hπ f q) F
      (hneg (unop j)) (hneg (unop k)))

/-- Each component is the canonical reader of the SAME original native page-two object. -/
theorem productTotalSourceOrdinarySecondE2FamilyNatIso_hom_app
    (j : Jᵒᵖ) (p q : ℤ) :
    ((productTotalSourceOrdinarySecondE2FamilyNatIso A X F R hR s hneg hπ).hom.app j)
        (p, q) =
      (productTotalOrdinarySecondE2AllIntIso (A.obj (unop j)) F (X.obj j)
        (R (unop j)) (hR (unop j)) (s (unop j)) (hneg (unop j)) p q).hom := rfl

end HomologicalComplex₂
