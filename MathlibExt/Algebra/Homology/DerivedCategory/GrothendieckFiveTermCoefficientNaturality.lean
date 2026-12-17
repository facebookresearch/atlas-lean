/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckOrdinaryE2CoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovFiveTermLeadingCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeGrothendieckFiveTerm

/-!
# Coefficient naturality of the original Grothendieck five-term maps

The actual ordinary second-page readers and the original Postnikov
abutment edges give the coefficient squares on all three five-term
maps adjoining \(d_2\). The middle targets remain the same iterated
right-derived cohomology objects.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wD} D] [EnoughInjectives D]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  [LocallySmall.{vA} A] [WellPowered.{vA} A]
  [HasWidePullbacks.{vA} A] [HasCoproducts.{vA} A]
  (F : C ⥤ D) [F.Additive] {G G' : D ⥤ A} [G.Additive] [G'.Additive]

/-- **Original iterated-target coefficient.** The middle coefficient
map is the actual \(H^n(R^+\tau)\) component on
\(R^+F(X[0])\).

Source: derived here. -/
abbrev nativeGrothendieckFiveTermTargetCoefficient (τ : G ⟶ G') (X : C) (n : ℤ) :
    nativeGrothendieckFiveTermTarget F G X n ⟶ nativeGrothendieckFiveTermTarget F G' X n :=
  (DerivedCategory.Plus.homologyFunctor A n).map
    (τ.rightDerivedFunctorPlus.app ((nativeGrothendieckPostnikovInputFunctor F).obj X))

/-- **Original leading-edge coefficient square.** The existing map
\(R^1G(R^0F(X))\to H^1(R^+G(R^+F(X[0])))\) commutes with
\(R^1\tau\) and the actual iterated-target coefficient map.

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckFiveTermFirst_coefficient_naturality
    (τ : G ⟶ G') (X : C) :
    (τ.rightDerived 1).app ((F.rightDerived 0).obj X) ≫
        nativeGrothendieckFiveTermFirst F G' X =
      nativeGrothendieckFiveTermFirst F G X ≫
        nativeGrothendieckFiveTermTargetCoefficient F τ X 1 := by
  let Y := (nativeGrothendieckPostnikovInputFunctor F).obj X
  letI : Y.IsGE 0 := F.nativeGrothendieckPostnikovInput_isGE X
  have h₀ := nativeGrothendieckPostnikovE2Iso_inv_coefficient_naturality F τ X 1 0
  have h₁ := nativePostnikovFiveTermFirstMap_coefficient_naturality τ Y
  unfold nativeGrothendieckFiveTermFirst
  calc
    _ = ((τ.rightDerived 1).app ((F.rightDerived 0).obj X) ≫
        (nativeGrothendieckPostnikovE2Iso F G' X 1 0).inv) ≫
        G'.nativePostnikovFiveTermFirstMap Y := by simp only [Category.assoc]
    _ = ((nativeGrothendieckPostnikovE2Iso F G X 1 0).inv ≫
        ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ Y).hom
          2 (by decide)).f (1, 0)) ≫ G'.nativePostnikovFiveTermFirstMap Y := by rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

/-- **Original degree-one-edge coefficient square.** The actual
degree-one iterated target and \(R^0\tau_{R^1F(X)}\) commute with
the existing zero-column edge to the second page.

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckFiveTermDegreeOne_coefficient_naturality
    (τ : G ⟶ G') (X : C) :
    nativeGrothendieckFiveTermTargetCoefficient F τ X 1 ≫
        nativeGrothendieckFiveTermDegreeOne F G' X =
      nativeGrothendieckFiveTermDegreeOne F G X ≫
        (τ.rightDerived 0).app ((F.rightDerived 1).obj X) := by
  let Y := (nativeGrothendieckPostnikovInputFunctor F).obj X
  letI : Y.IsGE 0 := F.nativeGrothendieckPostnikovInput_isGE X
  have h₀ := nativePostnikovFiveTermDegreeOneMap_coefficient_naturality τ Y
  have h₁ := nativeGrothendieckPostnikovE2Iso_coefficient_naturality F τ X 0 1
  unfold nativeGrothendieckFiveTermDegreeOne
  calc
    _ = (nativeGrothendieckFiveTermTargetCoefficient F τ X 1 ≫
        G'.nativePostnikovFiveTermDegreeOneMap Y) ≫
        (nativeGrothendieckPostnikovE2Iso F G' X 0 1).hom := by simp only [Category.assoc]
    _ = (G.nativePostnikovFiveTermDegreeOneMap Y ≫
        ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ Y).hom
          2 (by decide)).f (0, 1)) ≫
        (nativeGrothendieckPostnikovE2Iso F G' X 0 1).hom := by rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

/-- **Original degree-two-edge coefficient square.** The existing
quotient edge from \(R^2G(R^0F(X))\) to degree-two iterated
cohomology commutes with \(R^2\tau\) and the target coefficient.

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckFiveTermDegreeTwo_coefficient_naturality
    (τ : G ⟶ G') (X : C) :
    (τ.rightDerived 2).app ((F.rightDerived 0).obj X) ≫
        nativeGrothendieckFiveTermDegreeTwo F G' X =
      nativeGrothendieckFiveTermDegreeTwo F G X ≫
        nativeGrothendieckFiveTermTargetCoefficient F τ X 2 := by
  let Y := (nativeGrothendieckPostnikovInputFunctor F).obj X
  letI : Y.IsGE 0 := F.nativeGrothendieckPostnikovInput_isGE X
  have h₀ := nativeGrothendieckPostnikovE2Iso_inv_coefficient_naturality F τ X 2 0
  have h₁ := nativePostnikovFiveTermDegreeTwoMap_coefficient_naturality τ Y
  unfold nativeGrothendieckFiveTermDegreeTwo
  calc
    _ = ((τ.rightDerived 2).app ((F.rightDerived 0).obj X) ≫
        (nativeGrothendieckPostnikovE2Iso F G' X 2 0).inv) ≫
        G'.nativePostnikovFiveTermDegreeTwoMap Y := by simp only [Category.assoc]
    _ = ((nativeGrothendieckPostnikovE2Iso F G X 2 0).inv ≫
        ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ Y).hom
          2 (by decide)).f (2, 0)) ≫ G'.nativePostnikovFiveTermDegreeTwoMap Y := by rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

/-- **Original Grothendieck transgression coefficient square.** The
ordinary coefficients on \(R^0G(R^1F(X))\) and
\(R^2G(R^0F(X))\) commute with the same signed second-page
differential under the actual ordinary second-page readers.

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckFiveTermTransgression_coefficient_naturality
    (τ : G ⟶ G') (X : C) :
    (τ.rightDerived 0).app ((F.rightDerived 1).obj X) ≫
        nativeGrothendieckFiveTermTransgression F G' X =
      nativeGrothendieckFiveTermTransgression F G X ≫
        (τ.rightDerived 2).app ((F.rightDerived 0).obj X) := by
  let Y := (nativeGrothendieckPostnikovInputFunctor F).obj X
  let φ := nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ Y
  have h₀ := nativeGrothendieckPostnikovE2Iso_inv_coefficient_naturality F τ X 0 1
  have h₁ := φ.nativeFiveTermTransgression_naturality
  have h₂ := nativeGrothendieckPostnikovE2Iso_coefficient_naturality F τ X 2 0
  unfold nativeGrothendieckFiveTermTransgression
  calc
    _ = ((τ.rightDerived 0).app ((F.rightDerived 1).obj X) ≫
        (nativeGrothendieckPostnikovE2Iso F G' X 0 1).inv) ≫
        G'.nativePostnikovTransgression Y ≫ (nativeGrothendieckPostnikovE2Iso F G' X 2 0).hom := by
      simp only [Category.assoc]
    _ = ((nativeGrothendieckPostnikovE2Iso F G X 0 1).inv ≫
        (φ.hom 2 (by decide)).f (0, 1)) ≫ G'.nativePostnikovTransgression Y ≫
        (nativeGrothendieckPostnikovE2Iso F G' X 2 0).hom := by rw [h₀]
    _ = (nativeGrothendieckPostnikovE2Iso F G X 0 1).inv ≫
        ((φ.hom 2 (by decide)).f (0, 1) ≫ G'.nativePostnikovTransgression Y) ≫
        (nativeGrothendieckPostnikovE2Iso F G' X 2 0).hom := by simp only [Category.assoc]
    _ = (nativeGrothendieckPostnikovE2Iso F G X 0 1).inv ≫
        (G.nativePostnikovTransgression Y ≫ (φ.hom 2 (by decide)).f (2, 0)) ≫
        (nativeGrothendieckPostnikovE2Iso F G' X 2 0).hom := by rw [h₁]
    _ = (nativeGrothendieckPostnikovE2Iso F G X 0 1).inv ≫ G.nativePostnikovTransgression Y ≫
        ((φ.hom 2 (by decide)).f (2, 0) ≫
          (nativeGrothendieckPostnikovE2Iso F G' X 2 0).hom) := by simp only [Category.assoc]
    _ = _ := by rw [h₂]; simp only [Category.assoc]

end CategoryTheory.Functor
