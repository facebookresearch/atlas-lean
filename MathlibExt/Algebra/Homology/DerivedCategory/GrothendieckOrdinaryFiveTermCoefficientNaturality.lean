/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckFiveTermCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckComparisonCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckOrdinaryFiveTerm

/-!
# Coefficient squares at the ordinary composite abutment

The computed Grothendieck comparison carries the original iterated
five-term edge maps to ordinary \(R^n(GF)\). Its coefficient square
then identifies the middle coefficient with \(R^n(F\tau)\), under
the actual source-injective acyclicity hypotheses for both functors.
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
  [PreservesFiniteLimits G] [PreservesFiniteLimits G']
  (hG : ∀ (J : C) [Injective J] (p : ℕ), IsZero ((G.rightDerived (p + 1)).obj (F.obj J)))
  (hG' : ∀ (J : C) [Injective J] (p : ℕ), IsZero ((G'.rightDerived (p + 1)).obj (F.obj J)))

/-- **Ordinary leading-edge coefficient square.** The actual map
\(R^1G(R^0F(X))\to R^1(GF)(X)\) commutes with the two ordinary
derived coefficient maps, through the computed composition isomorphisms.

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckOrdinaryFiveTermFirst_coefficient_naturality
    (τ : G ⟶ G') (X : C) :
    (τ.rightDerived 1).app ((F.rightDerived 0).obj X) ≫
        nativeGrothendieckOrdinaryFiveTermFirst F G' hG' X =
      nativeGrothendieckOrdinaryFiveTermFirst F G hG X ≫
        ((whiskerLeft F τ).rightDerived 1).app X := by
  have h₀ := nativeGrothendieckFiveTermFirst_coefficient_naturality F τ X
  have h₁ := nativeGrothendieckOrdinaryCompositionIso_inv_coefficient_naturality
    F hG hG' τ X 1
  unfold nativeGrothendieckOrdinaryFiveTermFirst
  calc
    _ = ((τ.rightDerived 1).app ((F.rightDerived 0).obj X) ≫
        nativeGrothendieckFiveTermFirst F G' X) ≫
        (nativeGrothendieckOrdinaryCompositionIso F G' hG' X 1).inv := by
      simp only [Category.assoc]
    _ = (nativeGrothendieckFiveTermFirst F G X ≫
        nativeGrothendieckFiveTermTargetCoefficient F τ X 1) ≫
        (nativeGrothendieckOrdinaryCompositionIso F G' hG' X 1).inv := by rw [h₀]
    _ = nativeGrothendieckFiveTermFirst F G X ≫
        (nativeGrothendieckFiveTermTargetCoefficient F τ X 1 ≫
          (nativeGrothendieckOrdinaryCompositionIso F G' hG' X 1).inv) := by
      simp only [Category.assoc]
    _ = _ := by rw [← h₁]; simp only [Category.assoc]

/-- **Ordinary degree-one-edge coefficient square.** The original
map \(R^1(GF)(X)\to R^0G(R^1F(X))\) commutes with
\(R^1(F\tau)\) and \(R^0\tau\) through the actual composition
comparison and the original Postnikov quotient edge.

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckOrdinaryFiveTermDegreeOne_coefficient_naturality
    (τ : G ⟶ G') (X : C) :
    ((whiskerLeft F τ).rightDerived 1).app X ≫
        nativeGrothendieckOrdinaryFiveTermDegreeOne F G' hG' X =
      nativeGrothendieckOrdinaryFiveTermDegreeOne F G hG X ≫
        (τ.rightDerived 0).app ((F.rightDerived 1).obj X) := by
  have h₀ := nativeGrothendieckOrdinaryCompositionComparison_coefficient_naturality F τ X 1
  have h₁ := nativeGrothendieckFiveTermDegreeOne_coefficient_naturality F τ X
  unfold nativeGrothendieckOrdinaryFiveTermDegreeOne
  change ((whiskerLeft F τ).rightDerived 1).app X ≫
      (nativeGrothendieckOrdinaryCompositionComparison F G' X 1 ≫
        nativeGrothendieckFiveTermDegreeOne F G' X) =
    (nativeGrothendieckOrdinaryCompositionComparison F G X 1 ≫
      nativeGrothendieckFiveTermDegreeOne F G X) ≫
      (τ.rightDerived 0).app ((F.rightDerived 1).obj X)
  calc
    _ = (((whiskerLeft F τ).rightDerived 1).app X ≫
        nativeGrothendieckOrdinaryCompositionComparison F G' X 1) ≫
        nativeGrothendieckFiveTermDegreeOne F G' X := by simp only [Category.assoc]
    _ = (nativeGrothendieckOrdinaryCompositionComparison F G X 1 ≫
        nativeGrothendieckFiveTermTargetCoefficient F τ X 1) ≫
        nativeGrothendieckFiveTermDegreeOne F G' X := by rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

/-- **Ordinary degree-two-edge coefficient square.** The original
map \(R^2G(R^0F(X))\to R^2(GF)(X)\) commutes with
\(R^2\tau\) and \(R^2(F\tau)\), retaining the computed inverse
composition comparison.

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckOrdinaryFiveTermDegreeTwo_coefficient_naturality
    (τ : G ⟶ G') (X : C) :
    (τ.rightDerived 2).app ((F.rightDerived 0).obj X) ≫
        nativeGrothendieckOrdinaryFiveTermDegreeTwo F G' hG' X =
      nativeGrothendieckOrdinaryFiveTermDegreeTwo F G hG X ≫
        ((whiskerLeft F τ).rightDerived 2).app X := by
  have h₀ := nativeGrothendieckFiveTermDegreeTwo_coefficient_naturality F τ X
  have h₁ := nativeGrothendieckOrdinaryCompositionIso_inv_coefficient_naturality
    F hG hG' τ X 2
  unfold nativeGrothendieckOrdinaryFiveTermDegreeTwo
  calc
    _ = ((τ.rightDerived 2).app ((F.rightDerived 0).obj X) ≫
        nativeGrothendieckFiveTermDegreeTwo F G' X) ≫
        (nativeGrothendieckOrdinaryCompositionIso F G' hG' X 2).inv := by
      simp only [Category.assoc]
    _ = (nativeGrothendieckFiveTermDegreeTwo F G X ≫
        nativeGrothendieckFiveTermTargetCoefficient F τ X 2) ≫
        (nativeGrothendieckOrdinaryCompositionIso F G' hG' X 2).inv := by rw [h₀]
    _ = nativeGrothendieckFiveTermDegreeTwo F G X ≫
        (nativeGrothendieckFiveTermTargetCoefficient F τ X 2 ≫
          (nativeGrothendieckOrdinaryCompositionIso F G' hG' X 2).inv) := by
      simp only [Category.assoc]
    _ = _ := by rw [← h₁]; simp only [Category.assoc]

/-- **Ordinary initial-row coefficient map.** Its three components
are \(R^1\tau_{R^0F(X)}\), \(R^1(F\tau)_X\), and
\(R^0\tau_{R^1F(X)}\); the squares use the original five-term edges.

Source: derived here. -/
def nativeGrothendieckOrdinaryFiveTermInitialRowCoefficientMap (τ : G ⟶ G') (X : C) :
    nativeGrothendieckOrdinaryFiveTermInitialRow F G hG X ⟶
      nativeGrothendieckOrdinaryFiveTermInitialRow F G' hG' X where
  τ₁ := (τ.rightDerived 1).app ((F.rightDerived 0).obj X)
  τ₂ := ((whiskerLeft F τ).rightDerived 1).app X
  τ₃ := (τ.rightDerived 0).app ((F.rightDerived 1).obj X)
  comm₁₂ := nativeGrothendieckOrdinaryFiveTermFirst_coefficient_naturality F hG hG' τ X
  comm₂₃ := nativeGrothendieckOrdinaryFiveTermDegreeOne_coefficient_naturality F hG hG' τ X

/-- **Ordinary kernel-row coefficient map.** The ordinary
degree-one composite map, the coefficient on \(R^0G(R^1F(X))\),
and the coefficient on \(R^2G(R^0F(X))\) commute with the original
degree-one edge and transgression.

Source: derived here. -/
def nativeGrothendieckOrdinaryFiveTermKernelRowCoefficientMap (τ : G ⟶ G') (X : C) :
    nativeGrothendieckOrdinaryFiveTermKernelRow F G hG X ⟶
      nativeGrothendieckOrdinaryFiveTermKernelRow F G' hG' X where
  τ₁ := ((whiskerLeft F τ).rightDerived 1).app X
  τ₂ := (τ.rightDerived 0).app ((F.rightDerived 1).obj X)
  τ₃ := (τ.rightDerived 2).app ((F.rightDerived 0).obj X)
  comm₁₂ := nativeGrothendieckOrdinaryFiveTermDegreeOne_coefficient_naturality F hG hG' τ X
  comm₂₃ := nativeGrothendieckFiveTermTransgression_coefficient_naturality F τ X

/-- **Ordinary cokernel-row coefficient map.** The coefficients on
the two ordinary transgression terms and \(R^2(GF)(X)\) commute
with the unchanged transgression and original degree-two edge.

Source: derived here. -/
def nativeGrothendieckOrdinaryFiveTermCokernelRowCoefficientMap (τ : G ⟶ G') (X : C) :
    nativeGrothendieckOrdinaryFiveTermCokernelRow F G hG X ⟶
      nativeGrothendieckOrdinaryFiveTermCokernelRow F G' hG' X where
  τ₁ := (τ.rightDerived 0).app ((F.rightDerived 1).obj X)
  τ₂ := (τ.rightDerived 2).app ((F.rightDerived 0).obj X)
  τ₃ := ((whiskerLeft F τ).rightDerived 2).app X
  comm₁₂ := nativeGrothendieckFiveTermTransgression_coefficient_naturality F τ X
  comm₂₃ := nativeGrothendieckOrdinaryFiveTermDegreeTwo_coefficient_naturality F hG hG' τ X

end CategoryTheory.Functor
