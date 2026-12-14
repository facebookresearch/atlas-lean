/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalOrdinarySecondRowNat
public import MathlibExt.Algebra.Homology.SplitMappedHomologyRowNatNaturality
public import MathlibExt.CategoryTheory.Abelian.RightDerived.OpDualityCoefficientNaturality
public import MathlibExt.CategoryTheory.Abelian.RightDerived.SecondIndexedFamily

/-!
# Canonical ordinary E2 readers from actual split bicomplex row resolutions

An arbitrary family of native projective resolutions has its literal
complex equal to the source horizontal-homology row. Source splittings earn
the mapped-cell homology comparison. The existing signed second page, natural
restriction and opposite-derived comparison then give the actual ordinary
right-derived family. No expected page or derived comparison is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped ZeroObject

universe u v uD vD

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C] [HasProjectiveResolutions Cᵒᵖ]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (P : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  (F : C ⥤ D) [F.Additive] (X : GradedObject ℤ C)

local notation "rowC" i =>
  (HomologicalComplex₂.flipFunctor Cᵒᵖ (.down ℤ) (.down ℤ) ⋙
    ComplexShape.embeddingDownNatToInt.restrictionFunctor (HomologicalComplex Cᵒᵖ (.down ℤ)) ⋙
    (homologyFunctor Cᵒᵖ (.down ℤ) i).mapHomologicalComplex (.down ℕ))
local notation "rowD" i =>
  (HomologicalComplex₂.flipFunctor Dᵒᵖ (.down ℤ) (.down ℤ) ⋙
    ComplexShape.embeddingDownNatToInt.restrictionFunctor (HomologicalComplex Dᵒᵖ (.down ℤ)) ⋙
    (homologyFunctor Dᵒᵖ (.down ℤ) i).mapHomologicalComplex (.down ℕ))
local notation "MF" => mapBicomplex F.op P

variable (R : ∀ q : ℤ, ProjectiveResolution (op (X q)))
  (hR : ∀ q : ℤ, (R q).complex = (rowC q).obj P)
  (s : ∀ r : ℕ, Splitting (P.flip.X (r : ℤ)))

/-- The native computing Iso of the actual source row resolution reads mapped-cell homology. -/
def productTotalMappedCellDerivedRowIso (q : ℤ) (p : ℕ) :
    ((rowD q).obj MF).homology p ≅ (F.op.leftDerived p).obj (op (X q)) :=
  splitMappedHomologyRowNatDerivedIso F.op s q (R q) (hR q) p

/-- Unop retains the same natural row degree and native derived object. -/
def productTotalMappedCellCohomologyDerivedRowIso (q : ℤ) (p : ℕ) :
    ((rowD q).obj MF).unop.homology p ≅
      unop ((F.op.leftDerived p).obj (op (X q))) :=
  homologyUnop ((rowD q).obj MF) p ≪≫
    (productTotalMappedCellDerivedRowIso P F X R hR s q p).symm.unop

section Ordinary

variable [HasInjectiveResolutions C] [MF.HasTotal (.down ℤ)]

/-- The actual natural row computes the native ordinary derived object of the supplied family. -/
def productTotalOrdinarySecondRowIso (p : ℕ) (q : ℤ) :
    (productTotalSecondHomologyRowNat MF q).homology p ≅ (F.rightDerived p).obj (X q) :=
  (homologyFunctor D (.up ℕ) p).mapIso (productTotalSecondMappedCellRowNatIso MF q) ≪≫
    productTotalMappedCellCohomologyDerivedRowIso P F X R hR s q p ≪≫
    (F.rightDerivedOpIsoApp p (X q)).symm

variable (hneg : ∀ i r : ℤ, r < 0 → IsZero ((P.X i).X r))

/-- The SAME native second page has its canonical ordinary derived reader. -/
def productTotalOrdinarySecondE2Iso (p : ℕ) (q : ℤ) :
    (MF.dualResolutionTailSpectralSequence.page 2).X ((p : ℤ), q) ≅
      (F.rightDerived p).obj (X q) :=
  productTotalSecondE2HomologyRowNatIso MF
      (fun i r hr => F.op.map_isZero (hneg i r hr)) p q ≪≫
    productTotalOrdinarySecondRowIso P F X R hR s p q

/-- The reader retains the existing signed integer phase and original natural restriction. -/
theorem productTotalOrdinarySecondE2Iso_hom (p : ℕ) (q : ℤ) :
    (productTotalOrdinarySecondE2Iso P F X R hR s hneg p q).hom =
      (productTotalSecondE2HomologyRowNatIso MF
        (fun i r hr => F.op.map_isZero (hneg i r hr)) p q).hom ≫
          (productTotalOrdinarySecondRowIso P F X R hR s p q).hom := rfl

/-- All integer indices retain the literal ordinary derived family, with zero negative degree. -/
def productTotalOrdinarySecondE2AllIntIso (p q : ℤ) :
    (MF.dualResolutionTailSpectralSequence.page 2).X (p, q) ≅
      F.rightDerivedSecondFamily X (p, q) := by
  cases p with
  | ofNat p => exact productTotalOrdinarySecondE2Iso P F X R hR s hneg p q
  | negSucc p =>
      exact (productTotalSecondE2_isZero_neg MF
        (fun i r hr => F.op.map_isZero (hneg i r hr)) (Int.negSucc p) q (by omega)).isoZero

/-- The actual native second page and ordinary derived objects form one graded-family Iso. -/
def productTotalOrdinarySecondE2FamilyIso :
    (forget D (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ))).obj
        (MF.dualResolutionTailSpectralSequence.page 2) ≅ F.rightDerivedSecondFamily X :=
  GradedObject.isoMk _ _ (fun pq => productTotalOrdinarySecondE2AllIntIso
    P F X R hR s hneg pq.1 pq.2)

/-- Every family component is the original all-integer reader. -/
theorem productTotalOrdinarySecondE2FamilyIso_hom (p q : ℤ) :
    (productTotalOrdinarySecondE2FamilyIso P F X R hR s hneg).hom (p, q) =
      (productTotalOrdinarySecondE2AllIntIso P F X R hR s hneg p q).hom := rfl

end Ordinary

end HomologicalComplex₂
