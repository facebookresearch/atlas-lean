/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerivedCoefficientFunctors
public import MathlibExt.Algebra.Homology.DerivedCategory.NativePostnikovOrdinaryCoefficient
import Mathlib.Tactic

/-!
# Original Postnikov E₂ families on the native additive-functor category

The actual Postnikov spectral-object and fixed-page constructions are
functors of the original additive coefficient functor. The original
page-two reader identifies the whole coefficient family with the native
ordinary right-derived family evaluated on the original homology functor.
Its naturality is the proved native ordinary coefficient square.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable (C : Type uC) [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  (D : Type uD) [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]

/-- The actual native Postnikov spectral object is functorial in the
original native additive coefficient category. -/
def nativePostnikovSpectralObjectCoefficientFunctor :
    (C ⥤+ D) ⥤ (DerivedCategory.Plus C ⥤ Abelian.SpectralObject D EInt) where
  obj F := nativeRightDerivedPostnikovSpectralObjectFunctor F.obj
  map f := nativeRightDerivedPostnikovCoefficientNatTrans f.hom
  map_id F := nativeRightDerivedPostnikovCoefficientNatTrans_id
  map_comp f g := nativeRightDerivedPostnikovCoefficientNatTrans_comp f.hom g.hom

/-- Every fixed page is the original native page functor on the
native additive coefficient category. -/
def nativePostnikovPageCoefficientFunctor (r : ℤ) (hr : 2 ≤ r) :
    (C ⥤+ D) ⥤
      (DerivedCategory.Plus C ⥤ HomologicalComplex D (ComplexShape.up' (⟨r,1-r⟩ : ℤ × ℤ))) :=
  nativePostnikovSpectralObjectCoefficientFunctor C D ⋙
    (Functor.whiskeringRight (DerivedCategory.Plus C) (Abelian.SpectralObject D EInt)
      (HomologicalComplex D (ComplexShape.up' (⟨r,1-r⟩ : ℤ × ℤ)))).obj
      (Abelian.SpectralObject.spectralObjectPageFunctor
        Abelian.SpectralObject.coreE₂Cohomological r hr)

/-- The actual original page-two term is a functor of the coefficient
functor and the original derived input. -/
def nativePostnikovE2CoefficientFunctor (p : ℕ) (q : ℤ) :
    (C ⥤+ D) ⥤ (DerivedCategory.Plus C ⥤ D) :=
  nativePostnikovPageCoefficientFunctor C D 2 (by omega) ⋙
    (Functor.whiskeringRight (DerivedCategory.Plus C)
      (HomologicalComplex D (ComplexShape.up' (⟨2,-1⟩ : ℤ × ℤ))) D).obj
      (HomologicalComplex.eval D (ComplexShape.up' (⟨2,-1⟩ : ℤ × ℤ)) ((p : ℤ),q))

/-- The native ordinary right-derived family is evaluated on the
original homology functor in degree q. -/
def nativePostnikovOrdinaryE2CoefficientFunctor (p : ℕ) (q : ℤ) :
    (C ⥤+ D) ⥤ (DerivedCategory.Plus C ⥤ D) :=
  rightDerivedCoefficientFunctor C D p ⋙
    (Functor.whiskeringLeft (DerivedCategory.Plus C) C D).obj
      (DerivedCategory.Plus.homologyFunctor C q)

unseal Abelian.SpectralObject.spectralSequence in
/-- The original native page-two reader is a natural isomorphism on
the entire native category of additive coefficient functors. -/
def nativePostnikovOrdinaryE2CoefficientNatIso (p : ℕ) (q : ℤ) :
    nativePostnikovE2CoefficientFunctor C D p q ≅
      nativePostnikovOrdinaryE2CoefficientFunctor C D p q :=
  NatIso.ofComponents (fun F => nativeRightDerivedPostnikovOrdinaryE2NatIso F.obj p q)
    (fun f => nativeRightDerivedPostnikovOrdinaryE2NatIso_coefficient f.hom p q)

/-- Every original coefficient object retains the existing native
ordinary page-two reader. -/
@[simp]
theorem nativePostnikovOrdinaryE2CoefficientNatIso_app
    (F : C ⥤+ D) (p : ℕ) (q : ℤ) :
    (nativePostnikovOrdinaryE2CoefficientNatIso C D p q).app F =
      nativeRightDerivedPostnikovOrdinaryE2NatIso F.obj p q := rfl

/-- The original page-two coefficient morphism is the actual native
derived coefficient map on the original page, not a supplied map. -/
@[simp]
theorem nativePostnikovE2CoefficientFunctor_map_app
    {F G : C ⥤+ D} (f : F ⟶ G) (A : DerivedCategory.Plus C) (p : ℕ) (q : ℤ) :
    ((nativePostnikovE2CoefficientFunctor C D p q).map f).app A =
      ((nativeRightDerivedPostnikovCoefficientPageNatTrans f.hom 2 (by omega)).app A).f
        ((p : ℤ),q) := rfl

/-- The original ordinary coefficient morphism is the native ordinary
derived transformation evaluated on the original homology object. -/
@[simp]
theorem nativePostnikovOrdinaryE2CoefficientFunctor_map_app
    {F G : C ⥤+ D} (f : F ⟶ G) (A : DerivedCategory.Plus C) (p : ℕ) (q : ℤ) :
    ((nativePostnikovOrdinaryE2CoefficientFunctor C D p q).map f).app A =
      (NatTrans.rightDerived f.hom p).app ((DerivedCategory.Plus.homologyFunctor C q).obj A) := rfl

end CategoryTheory.Functor
