/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingleCoefficient
public import MathlibExt.Algebra.Homology.DerivedCategory.SingleFunctorShiftCoefficient
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovCoefficient
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovE2
import Mathlib.Tactic

/-!
# Native ordinary right-derived coefficients on Postnikov page two

The original Postnikov interval, shifted-single and derived-singleton
comparisons send the actual bounded-below derived coefficient map to the
native ordinary right-derived transformation. The second-page coefficient
square is therefore the square for the original ordinary map Rᵖα on Hᑫ(A),
not a map defined by transporting an unrelated representative.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

unseal Abelian.SpectralObject.spectralSequence in
/-- The actual native page-two coefficient map is read by the original
ordinary right-derived transformation on the original homology object. -/
@[reassoc]
theorem nativeRightDerivedPostnikovOrdinaryE2Iso_coefficient
    (A : DerivedCategory.Plus C) (p : ℕ) (q : ℤ) :
    ((nativeRightDerivedPostnikovCoefficientPageNatTrans α 2 (by omega)).app A).f ((p : ℤ),q) ≫
        (nativeRightDerivedPostnikovOrdinaryE2Iso G A p q).hom =
      (nativeRightDerivedPostnikovOrdinaryE2Iso F A p q).hom ≫
        (NatTrans.rightDerived α p).app ((DerivedCategory.Plus.homologyFunctor C q).obj A) := by
  let Y := (DerivedCategory.Plus.homologyFunctor C q).obj A
  let V := nativePostnikovInterval (DerivedCategory.Plus.TStructure.t (C := C)) A q (q+1)
  let σ := (nativeRightDerivedPostnikovIntervalSingleIso A q).hom
  let H := DerivedCategory.Plus.homologyFunctor D ((p : ℤ)+q)
  let H₀ := DerivedCategory.Plus.homologyFunctor D (p : ℤ)
  let cV := H.map (α.rightDerivedFunctorPlus.app V)
  let cq := H.map (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C q).obj Y))
  let c₀ := H₀.map (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj Y))
  let mF := H.map (F.rightDerivedFunctorPlus.map σ)
  let mG := H.map (G.rightDerivedFunctorPlus.map σ)
  let sF := (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso
    F.rightDerivedFunctorPlus (p : ℤ) q).hom.app Y
  let sG := (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso
    G.rightDerivedFunctorPlus (p : ℤ) q).hom.app Y
  let uF := (F.rightDerivedFunctorPlusSingleIso p).hom.app Y
  let uG := (G.rightDerivedFunctorPlusSingleIso p).hom.app Y
  let μ := (NatTrans.rightDerived α p).app Y
  have he :
      ((nativeRightDerivedPostnikovCoefficientPageNatTrans α 2 (by omega)).app A).f ((p : ℤ),q) ≫
          (nativeRightDerivedPostnikovPageTwoIntervalIso G A (p : ℤ) q).hom =
        (nativeRightDerivedPostnikovPageTwoIntervalIso F A (p : ℤ) q).hom ≫ cV :=
    nativeRightDerivedPostnikovCoefficientPageTwoIntervalIso α A (p : ℤ) q
  have hm : cV ≫ mG = mF ≫ cq := by
    simpa only [cV, mG, mF, cq, ← Functor.map_comp] using
      congrArg H.map (α.rightDerivedFunctorPlus.naturality σ).symm
  have hs : cq ≫ sG = sF ≫ c₀ :=
    DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso_coefficient_app
      α.rightDerivedFunctorPlus Y (p : ℤ) q
  have hu : c₀ ≫ uG = uF ≫ μ := rightDerivedFunctorPlusSingleIso_coefficient_app α Y p
  rw [nativeRightDerivedPostnikovOrdinaryE2Iso_hom, nativeRightDerivedPostnikovOrdinaryE2Iso_hom]
  change
    ((nativeRightDerivedPostnikovCoefficientPageNatTrans α 2 (by omega)).app A).f ((p : ℤ),q) ≫
        ((nativeRightDerivedPostnikovPageTwoIntervalIso G A (p : ℤ) q).hom ≫ mG ≫ sG ≫ uG) =
      ((nativeRightDerivedPostnikovPageTwoIntervalIso F A (p : ℤ) q).hom ≫ mF ≫ sF ≫ uF) ≫ μ
  calc
    ((nativeRightDerivedPostnikovCoefficientPageNatTrans α 2 (by omega)).app A).f ((p : ℤ),q) ≫
        ((nativeRightDerivedPostnikovPageTwoIntervalIso G A (p : ℤ) q).hom ≫ mG ≫ sG ≫ uG) =
      ((nativeRightDerivedPostnikovPageTwoIntervalIso F A (p : ℤ) q).hom ≫ cV) ≫
        (mG ≫ sG ≫ uG) := by rw [← Category.assoc, he]
    _ = (nativeRightDerivedPostnikovPageTwoIntervalIso F A (p : ℤ) q).hom ≫
        (mF ≫ cq) ≫ sG ≫ uG := by
          simpa only [Category.assoc] using congrArg
            (fun t => (nativeRightDerivedPostnikovPageTwoIntervalIso F A (p : ℤ) q).hom ≫
              t ≫ sG ≫ uG) hm
    _ = (nativeRightDerivedPostnikovPageTwoIntervalIso F A (p : ℤ) q).hom ≫
        mF ≫ (sF ≫ c₀) ≫ uG := by
          simpa only [Category.assoc] using congrArg
            (fun t => (nativeRightDerivedPostnikovPageTwoIntervalIso F A (p : ℤ) q).hom ≫
              mF ≫ t ≫ uG) hs
    _ = (nativeRightDerivedPostnikovPageTwoIntervalIso F A (p : ℤ) q).hom ≫
        mF ≫ sF ≫ (uF ≫ μ) := by
          simpa only [Category.assoc] using congrArg
            (fun t => (nativeRightDerivedPostnikovPageTwoIntervalIso F A (p : ℤ) q).hom ≫
              mF ≫ sF ≫ t) hu
    _ = ((nativeRightDerivedPostnikovPageTwoIntervalIso F A (p : ℤ) q).hom ≫
        mF ≫ sF ≫ uF) ≫ μ := by simp only [Category.assoc]

unseal Abelian.SpectralObject.spectralSequence in
/-- The original ordinary page-two natural isomorphism is compatible
with the actual coefficient natural transformation on the whole input category. -/
@[reassoc]
theorem nativeRightDerivedPostnikovOrdinaryE2NatIso_coefficient
    (p : ℕ) (q : ℤ) :
    Functor.whiskerRight (nativeRightDerivedPostnikovCoefficientPageNatTrans α 2 (by omega))
        (HomologicalComplex.eval D (ComplexShape.up' (⟨2,-1⟩ : ℤ × ℤ)) ((p : ℤ),q)) ≫
        (nativeRightDerivedPostnikovOrdinaryE2NatIso G p q).hom =
      (nativeRightDerivedPostnikovOrdinaryE2NatIso F p q).hom ≫
        Functor.whiskerLeft (DerivedCategory.Plus.homologyFunctor C q) (NatTrans.rightDerived α p) := by
  apply NatTrans.ext
  funext A
  simpa only [Functor.whiskerRight_app, Functor.whiskerLeft_app,
    HomologicalComplex.eval_map, NatTrans.comp_app,
    nativeRightDerivedPostnikovOrdinaryE2NatIso_app] using
      nativeRightDerivedPostnikovOrdinaryE2Iso_coefficient α A p q

unseal Abelian.SpectralObject.spectralSequence in
/-- The inverse original ordinary reader retains the native coefficient
map, so both directions use the same original ordinary transformation. -/
@[reassoc]
theorem nativeRightDerivedPostnikovOrdinaryE2Iso_inv_coefficient
    (A : DerivedCategory.Plus C) (p : ℕ) (q : ℤ) :
    (nativeRightDerivedPostnikovOrdinaryE2Iso F A p q).inv ≫
        (NatTrans.rightDerived α p).app ((DerivedCategory.Plus.homologyFunctor C q).obj A) =
      ((nativeRightDerivedPostnikovCoefficientPageNatTrans α 2 (by omega)).app A).f ((p : ℤ),q) ≫
        (nativeRightDerivedPostnikovOrdinaryE2Iso G A p q).inv := by
  apply (cancel_mono (nativeRightDerivedPostnikovOrdinaryE2Iso G A p q).hom).1
  simp only [Category.assoc, nativeRightDerivedPostnikovOrdinaryE2Iso_coefficient,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end CategoryTheory.Functor
