/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovE2
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovSupport
import Mathlib.Tactic

/-!
# Original first-quadrant Postnikov page-two readers

For connective native inputs the earned support conditions construct the
native `ℕ × ℕ` cohomological sequence. Its second page is the actual
ordinary right-derived value on the original homology object.
The page and interval readers are natural on the native connective
subcategory. No reindexing isomorphism with a supplied spectral sequence
is needed: both the sequence and its readers use the native first-quadrant
recipe directly.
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
  (F : C ⥤ D) [F.Additive]

/-- The first-quadrant recipe reads the actual original adjacent
interval at page two, with its original total degree. -/
def nativeRightDerivedPostnikovNatPageTwoIntervalIso
    (X : DerivedCategory.Plus C) [X.IsGE 0] (p q : ℕ) :
    ((nativeRightDerivedPostnikovSpectralSequenceNat F X).page 2).X (p,q) ≅
      (DerivedCategory.Plus.homologyFunctor D ((p : ℤ)+(q : ℤ))).obj
        (F.rightDerivedFunctorPlus.obj
          (nativePostnikovInterval (DerivedCategory.Plus.TStructure.t (C := C))
            X (q : ℤ) ((q : ℤ)+1))) :=
  (nativeRightDerivedPostnikovSpectralObject F X).spectralSequenceFirstPageXIso
    Abelian.SpectralObject.coreE₂CohomologicalNat (p,q)
    ((q : ℤ) : EInt) (((q : ℤ)+1) : EInt) rfl rfl ((p : ℤ)+(q : ℤ)) rfl

/-- The original native first-quadrant second page is the ordinary
right-derived value of the original homology object. -/
def nativeRightDerivedPostnikovNatOrdinaryE2Iso
    (X : DerivedCategory.Plus C) [X.IsGE 0] (p q : ℕ) :
    ((nativeRightDerivedPostnikovSpectralSequenceNat F X).page 2).X (p,q) ≅
      (F.rightDerived p).obj ((DerivedCategory.Plus.homologyFunctor C (q : ℤ)).obj X) :=
  nativeRightDerivedPostnikovNatPageTwoIntervalIso F X p q ≪≫
    (DerivedCategory.Plus.homologyFunctor D ((p : ℤ)+(q : ℤ))).mapIso
      (F.rightDerivedFunctorPlus.mapIso
        (nativeRightDerivedPostnikovIntervalSingleIso X (q : ℤ))) ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso
      F.rightDerivedFunctorPlus (p : ℤ) (q : ℤ)).app
      ((DerivedCategory.Plus.homologyFunctor C (q : ℤ)).obj X) ≪≫
    (F.rightDerivedFunctorPlusSingleIso p).app
      ((DerivedCategory.Plus.homologyFunctor C (q : ℤ)).obj X)

/-- Native first-quadrant pages form the existing fixed-page functor
on the actual native connective subcategory. -/
def nativeRightDerivedPostnikovNatPageFunctor (r : ℤ) (hr : 2 ≤ r) :
    ((DerivedCategory.Plus.TStructure.t (C := C)).ge 0).FullSubcategory ⥤
      HomologicalComplex D (ComplexShape.spectralSequenceNat (⟨r,1-r⟩ : ℤ × ℤ)) :=
  ((DerivedCategory.Plus.TStructure.t (C := C)).ge 0).ι ⋙
    nativeRightDerivedPostnikovSpectralObjectFunctor F ⋙
    Abelian.SpectralObject.spectralObjectPageFunctor
      Abelian.SpectralObject.coreE₂CohomologicalNat r hr

unseal Abelian.SpectralObject.spectralSequence in
/-- The actual native interval reader forms a natural isomorphism on
the original connective subcategory. -/
def nativeRightDerivedPostnikovNatPageTwoIntervalNatIso (p q : ℕ) :
    nativeRightDerivedPostnikovNatPageFunctor F 2 (by omega) ⋙
        HomologicalComplex.eval D
          (ComplexShape.spectralSequenceNat (⟨2,-1⟩ : ℤ × ℤ)) (p,q) ≅
      ((DerivedCategory.Plus.TStructure.t (C := C)).ge 0).ι ⋙
        ((DerivedCategory.Plus.TStructure.t (C := C)).ω₁.obj
          (mk₁ (homOfLE
            (show ((q : ℤ) : EInt) ≤ (((q : ℤ)+1) : EInt) by simp)))) ⋙
        F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D ((p : ℤ)+(q : ℤ)) :=
  NatIso.ofComponents
    (fun X => by
      letI : X.obj.IsGE 0 := ⟨X.property⟩
      exact nativeRightDerivedPostnikovNatPageTwoIntervalIso F X.obj p q)
    (fun {X Y} f => by
      letI : X.obj.IsGE 0 := ⟨X.property⟩
      letI : Y.obj.IsGE 0 := ⟨Y.property⟩
      exact Abelian.SpectralObject.pageMapComponent_spectralSequenceFirstPageXIso_hom
        ((nativeRightDerivedPostnikovSpectralObjectFunctor F).map f.hom)
        Abelian.SpectralObject.coreE₂CohomologicalNat (p,q)
        ((q : ℤ) : EInt) (((q : ℤ)+1) : EInt) rfl rfl
        ((p : ℤ)+(q : ℤ)-1) ((p : ℤ)+(q : ℤ)) ((p : ℤ)+(q : ℤ)+1)
        rfl (by omega) rfl)

/-- The ordinary native first-quadrant page-two reader is natural on
the original connective subcategory. -/
def nativeRightDerivedPostnikovNatOrdinaryE2NatIso (p q : ℕ) :
    nativeRightDerivedPostnikovNatPageFunctor F 2 (by omega) ⋙
        HomologicalComplex.eval D
          (ComplexShape.spectralSequenceNat (⟨2,-1⟩ : ℤ × ℤ)) (p,q) ≅
      ((DerivedCategory.Plus.TStructure.t (C := C)).ge 0).ι ⋙
        DerivedCategory.Plus.homologyFunctor C (q : ℤ) ⋙ F.rightDerived p :=
  nativeRightDerivedPostnikovNatPageTwoIntervalNatIso F p q ≪≫
    Functor.isoWhiskerLeft ((DerivedCategory.Plus.TStructure.t (C := C)).ge 0).ι
      (Functor.isoWhiskerRight
        (DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor (C := C) (q : ℤ))
        (F.rightDerivedFunctorPlus ⋙
          DerivedCategory.Plus.homologyFunctor D ((p : ℤ)+(q : ℤ)))) ≪≫
    Functor.isoWhiskerLeft
      (((DerivedCategory.Plus.TStructure.t (C := C)).ge 0).ι ⋙
        DerivedCategory.Plus.homologyFunctor C (q : ℤ))
      (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso
        F.rightDerivedFunctorPlus (p : ℤ) (q : ℤ)) ≪≫
    Functor.isoWhiskerLeft
      (((DerivedCategory.Plus.TStructure.t (C := C)).ge 0).ι ⋙
        DerivedCategory.Plus.homologyFunctor C (q : ℤ))
      (F.rightDerivedFunctorPlusSingleIso p)

end CategoryTheory.Functor
