/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativePostnikovOrdinaryCoefficient
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovFirstQuadrant
import Mathlib.Tactic

/-!
# Native first-quadrant ordinary coefficient readers

For an actual connective input, the native natural-index page-two term
and the native integer-index term both read the same original adjacent
interval. Their constructed comparison preserves the actual coefficient
maps. The original ordinary reader on the natural-index page therefore
sends the actual native derived coefficient map to the native ordinary
right-derived transformation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits ComposableArrows
open CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

unseal Abelian.SpectralObject.spectralSequence in
/-- The actual connective input gives the original native
natural-index fixed-page coefficient map. -/
def nativeRightDerivedPostnikovNatCoefficientPageMap
    (A : DerivedCategory.Plus C) [A.IsGE 0] (r : ℤ) (hr : 2 ≤ r) :
    (nativeRightDerivedPostnikovSpectralSequenceNat F A).page r hr ⟶
      (nativeRightDerivedPostnikovSpectralSequenceNat G A).page r hr :=
  (nativeRightDerivedPostnikovCoefficientMap α A).spectralSequencePageMap
    Abelian.SpectralObject.coreE₂CohomologicalNat r hr

unseal Abelian.SpectralObject.spectralSequence in
/-- The natural-index coefficient map retains the original adjacent
interval and actual bounded-below derived coefficient map. -/
@[reassoc]
theorem nativeRightDerivedPostnikovNatCoefficientIntervalIso
    (A : DerivedCategory.Plus C) [A.IsGE 0] (p q : ℕ) :
    (nativeRightDerivedPostnikovNatCoefficientPageMap α A 2 (by omega)).f (p,q) ≫
        (nativeRightDerivedPostnikovNatPageTwoIntervalIso G A p q).hom =
      (nativeRightDerivedPostnikovNatPageTwoIntervalIso F A p q).hom ≫
        (DerivedCategory.Plus.homologyFunctor D ((p : ℤ)+(q : ℤ))).map
          (α.rightDerivedFunctorPlus.app
            (nativePostnikovInterval (DerivedCategory.Plus.TStructure.t (C := C))
              A (q : ℤ) ((q : ℤ)+1))) := by
  exact Abelian.SpectralObject.pageMapComponent_spectralSequenceFirstPageXIso_hom
    (nativeRightDerivedPostnikovCoefficientMap α A)
    Abelian.SpectralObject.coreE₂CohomologicalNat (p,q)
    ((q : ℤ) : EInt) (((q : ℤ)+1) : EInt) rfl rfl
    ((p : ℤ)+(q : ℤ)-1) ((p : ℤ)+(q : ℤ)) ((p : ℤ)+(q : ℤ)+1) rfl (by omega) rfl

/-- The native natural and integer second pages compare through their
same original interval reader, not through a supplied reindexing. -/
def nativeRightDerivedPostnikovNatIntPageTwoIso
    (F : C ⥤ D) [F.Additive] (A : DerivedCategory.Plus C) [A.IsGE 0] (p q : ℕ) :
    ((nativeRightDerivedPostnikovSpectralSequenceNat F A).page 2).X (p,q) ≅
      ((nativeRightDerivedPostnikovSpectralSequence F A).page 2).X ((p : ℤ),(q : ℤ)) :=
  nativeRightDerivedPostnikovNatPageTwoIntervalIso F A p q ≪≫
    (nativeRightDerivedPostnikovPageTwoIntervalIso F A (p : ℤ) (q : ℤ)).symm

unseal Abelian.SpectralObject.spectralSequence in
/-- The original natural-to-integer page comparison preserves the
actual coefficient map on both original native recipes. -/
@[reassoc]
theorem nativeRightDerivedPostnikovNatIntPageTwoIso_coefficient
    (A : DerivedCategory.Plus C) [A.IsGE 0] (p q : ℕ) :
    (nativeRightDerivedPostnikovNatCoefficientPageMap α A 2 (by omega)).f (p,q) ≫
        (nativeRightDerivedPostnikovNatIntPageTwoIso G A p q).hom =
      (nativeRightDerivedPostnikovNatIntPageTwoIso F A p q).hom ≫
        ((nativeRightDerivedPostnikovCoefficientPageNatTrans α 2 (by omega)).app A).f
          ((p : ℤ),(q : ℤ)) := by
  apply (cancel_mono (nativeRightDerivedPostnikovPageTwoIntervalIso G A (p : ℤ) (q : ℤ)).hom).1
  simp only [nativeRightDerivedPostnikovNatIntPageTwoIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [nativeRightDerivedPostnikovCoefficientPageTwoIntervalIso]
  simp only [Iso.inv_hom_id_assoc]
  exact nativeRightDerivedPostnikovNatCoefficientIntervalIso α A p q

/-- The original ordinary reader on the natural-index page is the
same original reader after the constructed native page comparison. -/
theorem nativeRightDerivedPostnikovNatOrdinaryE2Iso_comparison
    (F : C ⥤ D) [F.Additive] (A : DerivedCategory.Plus C) [A.IsGE 0] (p q : ℕ) :
    nativeRightDerivedPostnikovNatIntPageTwoIso F A p q ≪≫
        nativeRightDerivedPostnikovOrdinaryE2Iso F A p (q : ℤ) =
      nativeRightDerivedPostnikovNatOrdinaryE2Iso F A p q := by
  apply Iso.ext
  simp only [nativeRightDerivedPostnikovNatIntPageTwoIso,
    nativeRightDerivedPostnikovOrdinaryE2Iso, nativeRightDerivedPostnikovNatOrdinaryE2Iso,
    Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

unseal Abelian.SpectralObject.spectralSequence in
/-- The actual first-quadrant native coefficient map is the native
ordinary right-derived transformation through the original reader. -/
@[reassoc]
theorem nativeRightDerivedPostnikovNatOrdinaryE2Iso_coefficient
    (A : DerivedCategory.Plus C) [A.IsGE 0] (p q : ℕ) :
    (nativeRightDerivedPostnikovNatCoefficientPageMap α A 2 (by omega)).f (p,q) ≫
        (nativeRightDerivedPostnikovNatOrdinaryE2Iso G A p q).hom =
      (nativeRightDerivedPostnikovNatOrdinaryE2Iso F A p q).hom ≫
        (NatTrans.rightDerived α p).app
          ((DerivedCategory.Plus.homologyFunctor C (q : ℤ)).obj A) := by
  have hF : (nativeRightDerivedPostnikovNatOrdinaryE2Iso F A p q).hom =
      (nativeRightDerivedPostnikovNatIntPageTwoIso F A p q).hom ≫
        (nativeRightDerivedPostnikovOrdinaryE2Iso F A p (q : ℤ)).hom :=
    (congrArg Iso.hom (nativeRightDerivedPostnikovNatOrdinaryE2Iso_comparison F A p q)).symm
  have hG : (nativeRightDerivedPostnikovNatOrdinaryE2Iso G A p q).hom =
      (nativeRightDerivedPostnikovNatIntPageTwoIso G A p q).hom ≫
        (nativeRightDerivedPostnikovOrdinaryE2Iso G A p (q : ℤ)).hom :=
    (congrArg Iso.hom (nativeRightDerivedPostnikovNatOrdinaryE2Iso_comparison G A p q)).symm
  rw [hF, hG, ← Category.assoc,
    nativeRightDerivedPostnikovNatIntPageTwoIso_coefficient, Category.assoc,
    nativeRightDerivedPostnikovOrdinaryE2Iso_coefficient]
  simp only [Category.assoc]

end CategoryTheory.Functor
