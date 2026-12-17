/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovE2
public import MathlibExt.Algebra.Homology.DerivedCategory.SingleShiftCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveResolutionCoefficientReaders
public import MathlibExt.Algebra.Homology.SpectralObject.FirstPageMapNaturality

/-!
# The ordinary second-page coefficient map

The coefficient map of the original Postnikov sequence becomes the
ordinary map \(R^p\tau\) under the existing second-page reader. The proof
uses that reader's interval, single-complex, shift, and ordinary-resolution
factors in their original order.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Functor

universe uC vC wC uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  {G G' : C ⥤ A} [G.Additive] [G'.Additive]

unseal Abelian.SpectralObject.spectralSequence in
/-- **Second-page interval coefficient square.** The constructed
sequence map reads \(H^{p+q}(R^+\tau)\) on the same adjacent Postnikov
interval \([q,q+1)\).

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovPageTwoIntervalIso_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (p q : ℤ) :
    ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom 2 (by rfl)).f
        (p, q) ≫ (nativeRightDerivedPostnikovPageTwoIntervalIso G' X p q).hom =
      (nativeRightDerivedPostnikovPageTwoIntervalIso G X p q).hom ≫
        (DerivedCategory.Plus.homologyFunctor A (p + q)).map
          (τ.rightDerivedFunctorPlus.app
            (nativePostnikovInterval (DerivedCategory.Plus.TStructure.t (C := C))
              X q (q + 1))) := by
  have h := Abelian.SpectralObject.Hom.spectralSequenceFirstPageXIso_hom
    Abelian.SpectralObject.coreE₂Cohomological
    (nativeRightDerivedPostnikovCoefficientMap τ X) (p, q)
  simpa only [nativeRightDerivedPostnikovCoefficientSpectralSequenceMap,
    nativeRightDerivedPostnikovCoefficientMap_hom_app,
    nativeRightDerivedPostnikovPageTwoIntervalIso, nativePostnikovPageTwoIntervalIso] using h

/-- **Ordinary second-page coefficient square.** Under the original
reader \(E_2^{p,q}\cong R^pG(H^qX)\), the sequence map induced by
\(\tau:G\to G'\) is exactly \(R^p\tau_{H^qX}\).

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovOrdinaryE2Iso_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (p : ℕ) (q : ℤ) :
    ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom 2 (by rfl)).f
        ((p : ℤ), q) ≫ (nativeRightDerivedPostnikovOrdinaryE2Iso G' X p q).hom =
      (nativeRightDerivedPostnikovOrdinaryE2Iso G X p q).hom ≫
        (τ.rightDerived p).app ((DerivedCategory.Plus.homologyFunctor C q).obj X) := by
  let H := DerivedCategory.Plus.homologyFunctor A ((p : ℤ) + q)
  let M := (DerivedCategory.Plus.homologyFunctor C q).obj X
  let K := nativePostnikovInterval (DerivedCategory.Plus.TStructure.t (C := C)) X q (q + 1)
  let s := (nativeRightDerivedPostnikovIntervalSingleIso X q).hom
  let bG := (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso
    G.rightDerivedFunctorPlus (p : ℤ) q).hom.app M
  let bG' := (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso
    G'.rightDerivedFunctorPlus (p : ℤ) q).hom.app M
  let cG := (G.rightDerivedFunctorPlusSingleIso p).hom.app M
  let cG' := (G'.rightDerivedFunctorPlusSingleIso p).hom.app M
  have h₀ := nativeRightDerivedPostnikovPageTwoIntervalIso_coefficient_naturality
    τ X (p : ℤ) q
  have h₁ : H.map (τ.rightDerivedFunctorPlus.app K) ≫ H.map (G'.rightDerivedFunctorPlus.map s) =
      H.map (G.rightDerivedFunctorPlus.map s) ≫
        H.map (τ.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C q).obj M)) := by
    simpa only [← H.map_comp] using
      congrArg (fun f => H.map f) (τ.rightDerivedFunctorPlus.naturality s).symm
  have h₂ := DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso_coefficient_naturality
    τ.rightDerivedFunctorPlus (p : ℤ) q M
  have h₃ := rightDerivedFunctorPlusSingleIso_coefficient_naturality τ p M
  rw [nativeRightDerivedPostnikovOrdinaryE2Iso_hom,
    nativeRightDerivedPostnikovOrdinaryE2Iso_hom]
  calc
    _ = (((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom 2
        (by rfl)).f ((p : ℤ), q) ≫
        (nativeRightDerivedPostnikovPageTwoIntervalIso G' X (p : ℤ) q).hom) ≫
        H.map (G'.rightDerivedFunctorPlus.map s) ≫ bG' ≫ cG' := by
      simp only [Category.assoc]
    _ = ((nativeRightDerivedPostnikovPageTwoIntervalIso G X (p : ℤ) q).hom ≫
        H.map (τ.rightDerivedFunctorPlus.app K)) ≫
        H.map (G'.rightDerivedFunctorPlus.map s) ≫ bG' ≫ cG' := by rw [h₀]
    _ = (nativeRightDerivedPostnikovPageTwoIntervalIso G X (p : ℤ) q).hom ≫
        (H.map (τ.rightDerivedFunctorPlus.app K) ≫
          H.map (G'.rightDerivedFunctorPlus.map s)) ≫ bG' ≫ cG' := by
      simp only [Category.assoc]
    _ = (nativeRightDerivedPostnikovPageTwoIntervalIso G X (p : ℤ) q).hom ≫
        (H.map (G.rightDerivedFunctorPlus.map s) ≫
          H.map (τ.rightDerivedFunctorPlus.app
            ((DerivedCategory.Plus.singleFunctor C q).obj M))) ≫ bG' ≫ cG' := by rw [h₁]
    _ = (nativeRightDerivedPostnikovPageTwoIntervalIso G X (p : ℤ) q).hom ≫
        H.map (G.rightDerivedFunctorPlus.map s) ≫
        (H.map (τ.rightDerivedFunctorPlus.app
          ((DerivedCategory.Plus.singleFunctor C q).obj M)) ≫ bG') ≫ cG' := by
      simp only [Category.assoc]
    _ = (nativeRightDerivedPostnikovPageTwoIntervalIso G X (p : ℤ) q).hom ≫
        H.map (G.rightDerivedFunctorPlus.map s) ≫
        (bG ≫ (DerivedCategory.Plus.homologyFunctor A (p : ℤ)).map
          (τ.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj M))) ≫
        cG' := by rw [h₂]
    _ = (nativeRightDerivedPostnikovPageTwoIntervalIso G X (p : ℤ) q).hom ≫
        H.map (G.rightDerivedFunctorPlus.map s) ≫ bG ≫
        ((DerivedCategory.Plus.homologyFunctor A (p : ℤ)).map
          (τ.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj M)) ≫
          cG') := by simp only [Category.assoc]
    _ = (nativeRightDerivedPostnikovPageTwoIntervalIso G X (p : ℤ) q).hom ≫
        H.map (G.rightDerivedFunctorPlus.map s) ≫ bG ≫
        (cG ≫ (τ.rightDerived p).app M) := by rw [h₃]
    _ = _ := by simp only [Category.assoc]

end CategoryTheory.Functor
