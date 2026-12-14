/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalDerivedSecondPageCoefficient
public import MathlibExt.Algebra.Homology.ProductTotalDerivedSecondPageMorphism

/-!
# The joint original E2 source and coefficient square

The actual native page-two maps of an augmentation-compatible source map
commute with an arbitrary additive coefficient transformation. This follows
from the constructed canonical reader and native derived-functor naturality.
The maps remain the original sequence maps; no conjugated substitute is defined.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v uD vD

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  [HasProjectiveResolutions Cᵒᵖ]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (PA PB : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  (X Y : GradedObject ℤ C)

local notation "rowC" i =>
  (HomologicalComplex₂.flipFunctor Cᵒᵖ (.down ℤ) (.down ℤ) ⋙
    ComplexShape.embeddingDownNatToInt.restrictionFunctor (HomologicalComplex Cᵒᵖ (.down ℤ)) ⋙
    (homologyFunctor Cᵒᵖ (.down ℤ) i).mapHomologicalComplex (.down ℕ))

variable (RA : ∀ q : ℤ, ProjectiveResolution (op (X q)))
  (RB : ∀ q : ℤ, ProjectiveResolution (op (Y q)))
  (hRA : ∀ q : ℤ, (RA q).complex = (rowC q).obj PA)
  (hRB : ∀ q : ℤ, (RB q).complex = (rowC q).obj PB)
  (sA : ∀ r : ℕ, Splitting (PA.flip.X (r : ℤ)))
  (sB : ∀ r : ℕ, Splitting (PB.flip.X (r : ℤ)))
  (f : X ⟶ Y) (w : PB ⟶ PA)
  (hπ : ∀ q : ℤ,
    ((eqToIso (hRB q)).hom ≫ (rowC q).map w ≫ (eqToIso (hRA q)).inv).f 0 ≫ (RA q).π.f 0 =
      (RB q).π.f 0 ≫ (f q).op)
  (hnegA : ∀ i r : ℤ, r < 0 → IsZero ((PA.X i).X r))
  (hnegB : ∀ i r : ℤ, r < 0 → IsZero ((PB.X i).X r))
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)
  [(mapBicomplex F.op PA).HasTotal (.down ℤ)]
  [(mapBicomplex F.op PB).HasTotal (.down ℤ)]
  [(mapBicomplex G.op PA).HasTotal (.down ℤ)]
  [(mapBicomplex G.op PB).HasTotal (.down ℤ)]

local notation "U" => forget D (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ))
local notation "mF" => U.map ((ResolutionProductTailComplexMorphism.spectralSequenceHom
  (((F.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).map w)).hom
    2 (by omega))
local notation "mG" => U.map ((ResolutionProductTailComplexMorphism.spectralSequenceHom
  (((G.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).map w)).hom
    2 (by omega))
local notation "a" P => U.map ((ResolutionProductTailCoefficient.spectralSequenceMap P α).hom
  2 (by omega))

/-- The original E2 family maps commute in the actual source/coefficient square. -/
include hπ in
theorem productTotalOrdinarySecondE2Family_joint : mF ≫ a PB = a PA ≫ mG := by
  let eFA := productTotalOrdinarySecondE2FamilyIso PA F X RA hRA sA hnegA
  let eGA := productTotalOrdinarySecondE2FamilyIso PA G X RA hRA sA hnegA
  let eFB := productTotalOrdinarySecondE2FamilyIso PB F Y RB hRB sB hnegB
  let eGB := productTotalOrdinarySecondE2FamilyIso PB G Y RB hRB sB hnegB
  let nX := NatTrans.rightDerivedSecondFamily α X
  let nY := NatTrans.rightDerivedSecondFamily α Y
  let fF := F.rightDerivedSecondFamilyMap f
  let fG := G.rightDerivedSecondFamilyMap f
  have hF := productTotalOrdinarySecondE2FamilyIso_morphism
    PA PB X Y RA RB hRA hRB sA sB f w hπ F hnegA hnegB
  have hG := productTotalOrdinarySecondE2FamilyIso_morphism
    PA PB X Y RA RB hRA hRB sA sB f w hπ G hnegA hnegB
  have hA := productTotalOrdinarySecondE2FamilyIso_coefficient PA X RA hRA sA α hnegA
  have hB := productTotalOrdinarySecondE2FamilyIso_coefficient PB Y RB hRB sB α hnegB
  have hnative := NatTrans.rightDerivedSecondFamily_naturality α f
  apply (cancel_mono eGB.hom).1
  calc
    (mF ≫ a PB) ≫ eGB.hom = mF ≫ (a PB ≫ eGB.hom) := Category.assoc _ _ _
    _ = mF ≫ (eFB.hom ≫ nY) := congrArg (fun g => mF ≫ g) hB
    _ = (mF ≫ eFB.hom) ≫ nY := (Category.assoc _ _ _).symm
    _ = (eFA.hom ≫ fF) ≫ nY := congrArg (fun g => g ≫ nY) hF
    _ = eFA.hom ≫ (fF ≫ nY) := Category.assoc _ _ _
    _ = eFA.hom ≫ (nX ≫ fG) := congrArg (fun g => eFA.hom ≫ g) hnative
    _ = (eFA.hom ≫ nX) ≫ fG := (Category.assoc _ _ _).symm
    _ = (a PA ≫ eGA.hom) ≫ fG := congrArg (fun g => g ≫ fG) hA.symm
    _ = a PA ≫ (eGA.hom ≫ fG) := Category.assoc _ _ _
    _ = a PA ≫ (mG ≫ eGB.hom) := congrArg (fun g => a PA ≫ g) hG.symm
    _ = (a PA ≫ mG) ≫ eGB.hom := (Category.assoc _ _ _).symm

end HomologicalComplex₂
