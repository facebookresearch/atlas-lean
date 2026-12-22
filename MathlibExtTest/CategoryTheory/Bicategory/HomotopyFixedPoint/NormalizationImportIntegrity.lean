/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.TerminalNormalizationAdjunction
import MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.TerminalNormalizationCoherence
import MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.UnitMultiplication
import MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.UnitReduction

/-!
# Ordinary clients of weak terminal-component normalization

The displayed equalities retain the given trivializations, their inverses,
and the ambient associators and unitors. The two-cell naturality client has
no invertibility hypothesis. These are coordinate and comparison equations,
not a construction of a homotopy-fixed-point bicategory.
-/

open CategoryTheory Category Bicategory
open CategoryTheory.Bicategory.IdentityLoop.UnitNormalization
open CategoryTheory.Bicategory.IdentityLoop.TerminalComponent

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]
  {x y : B} {Θ : x ⟶ x} {J : x ⟶ x} {K : y ⟶ y}

example (M : Θ ≅ 𝟙 x) : Θ ≫ Θ ≅ Θ := unitMultiplication M

example (M : Θ ≅ 𝟙 x) :
    (unitMultiplication M).hom = Θ ◁ M.hom ≫ (ρ_ Θ).hom :=
  unitMultiplication_hom M

example (M : Θ ≅ 𝟙 x) :
    unitMultiplication M = whiskerRightIso M Θ ≪≫ (λ_ Θ) :=
  unitMultiplication_left M

example (M : Θ ≅ 𝟙 x) (P : Θ ≫ Θ ≅ Θ)
    (h : P.hom = Θ ◁ M.hom ≫ (ρ_ Θ).hom) : P = unitMultiplication M :=
  unitMultiplication_unique M P h

example (M : Θ ≅ 𝟙 x) :
    whiskerRightIso (unitMultiplication M) Θ ≪≫ unitMultiplication M =
      (α_ Θ Θ Θ) ≪≫ whiskerLeftIso Θ (unitMultiplication M) ≪≫
        unitMultiplication M :=
  unitMultiplication_associativity M

example (Mx : J ≅ 𝟙 x) (My : K ≅ 𝟙 y) (f : x ⟶ y) :
    (Bicategory.unitNaturalityIso f Mx My).inv ▷ K ≫
        (α_ f K K).hom ≫ f ◁ (unitMultiplication My).hom =
      (α_ J f K).hom ≫ Mx.hom ▷ (f ≫ K) ≫ (λ_ (f ≫ K)).hom :=
  unitNaturalityIso_multiplication_step Mx My f

example (Mx : J ≅ 𝟙 x) (My : K ≅ 𝟙 y) (f : x ⟶ y) :
    (α_ J J f).hom ≫ J ◁ (Bicategory.unitNaturalityIso f Mx My).inv ≫
        (α_ J f K).inv ≫ (Bicategory.unitNaturalityIso f Mx My).inv ▷ K ≫
        (α_ f K K).hom ≫ f ◁ (unitMultiplication My).hom =
      (unitMultiplication Mx).hom ▷ f ≫ (Bicategory.unitNaturalityIso f Mx My).inv :=
  unitNaturalityIso_multiplication Mx My f

example (Mx : J ≅ 𝟙 x) (My : K ≅ 𝟙 y) {f g : x ⟶ y} (η : f ⟶ g) :
    J ◁ η ≫ (Bicategory.unitNaturalityIso g Mx My).inv =
      (Bicategory.unitNaturalityIso f Mx My).inv ≫ η ▷ K :=
  Bicategory.unitNaturalityIso_inv_naturality Mx My η

example (Mx : J ≅ 𝟙 x) (My : K ≅ 𝟙 y) (f : x ⟶ y) :
    (Bicategory.unitNaturalityIso f Mx My).inv ≫ f ◁ My.hom =
      Mx.hom ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv :=
  Coherence.comparison_identity Mx My f

example (Mx : J ≅ 𝟙 x) (My : K ≅ 𝟙 y) (f : x ⟶ y) :
    (Bicategory.unitNaturalityIso f Mx My).inv ≫ f ◁ (unitMultiplication My).inv =
      (unitMultiplication Mx).inv ▷ f ≫
        (α_ J J f).hom ≫ J ◁ (Bicategory.unitNaturalityIso f Mx My).inv ≫
        (α_ J f K).inv ≫ (Bicategory.unitNaturalityIso f Mx My).inv ▷ K ≫
        (α_ f K K).hom :=
  Coherence.comparison_composition Mx My f

example (x : B) : unitMultiplication (Iso.refl (𝟙 x)) = ρ_ (𝟙 x) :=
  Coherence.multiplication_identity x

example (M : J ≅ 𝟙 x) :
    (Bicategory.unitNaturalityIso (𝟙 x) M (Iso.refl (𝟙 x))).symm =
      (ρ_ J) ≪≫ M ≪≫ (λ_ (𝟙 x)).symm :=
  Coherence.comparison_to_identity M

example (M : J ≅ 𝟙 x) :
    (Bicategory.unitNaturalityIso (𝟙 x) (Iso.refl (𝟙 x)) M).symm =
      (ρ_ (𝟙 x)) ≪≫ M.symm ≪≫ (λ_ J).symm :=
  Coherence.comparison_from_identity M

example (M : J ≅ 𝟙 x) :
    (unitMultiplication M).symm = (λ_ J).symm ≪≫ whiskerRightIso M.symm J :=
  Coherence.multiplication_inverse M

example (M : J ≅ 𝟙 x) :
    J ◁ (ρ_ (𝟙 x)).inv ≫ (α_ J (𝟙 x) (𝟙 x)).inv ≫
        ((ρ_ J).hom ≫ M.hom ≫ (λ_ (𝟙 x)).inv) ▷ (𝟙 x) ≫
        (α_ (𝟙 x) (𝟙 x) (𝟙 x)).hom ≫
        (𝟙 x) ◁ ((ρ_ (𝟙 x)).hom ≫ M.inv ≫ (λ_ J).inv) ≫
        (α_ (𝟙 x) (𝟙 x) J).inv =
      (ρ_ J).hom ≫ (λ_ J).inv ≫ (ρ_ (𝟙 x)).inv ▷ J :=
  AdjunctionCoherence.unit_naturality M

example (M : J ≅ 𝟙 x) :
    (𝟙 x) ◁ (ρ_ (𝟙 x)).hom ≫ ((ρ_ (𝟙 x)).hom ≫ (λ_ (𝟙 x)).inv) =
      (α_ (𝟙 x) (𝟙 x) (𝟙 x)).inv ≫
        ((ρ_ (𝟙 x)).hom ≫ M.inv ≫ (λ_ J).inv) ▷ (𝟙 x) ≫
        (α_ (𝟙 x) J (𝟙 x)).hom ≫
        (𝟙 x) ◁ ((ρ_ J).hom ≫ M.hom ≫ (λ_ (𝟙 x)).inv) ≫
        (α_ (𝟙 x) (𝟙 x) (𝟙 x)).inv ≫ (ρ_ (𝟙 x)).hom ▷ (𝟙 x) :=
  AdjunctionCoherence.counit_naturality M

example (M : J ≅ 𝟙 x) :
    (𝟙 x) ◁ (ρ_ (𝟙 x)).hom ≫ ((ρ_ (𝟙 x)).hom ≫ (λ_ (𝟙 x)).inv) =
      ((α_ (𝟙 x) (𝟙 x) (𝟙 x)).inv ≫
        ((ρ_ (𝟙 x)).hom ≫ M.inv ≫ (λ_ J).inv) ▷ (𝟙 x) ≫
        (α_ (𝟙 x) J (𝟙 x)).hom ≫
        (𝟙 x) ◁ ((ρ_ J).hom ≫ M.hom ≫ (λ_ (𝟙 x)).inv) ≫
        (α_ (𝟙 x) (𝟙 x) (𝟙 x)).inv) ≫ (ρ_ (𝟙 x)).hom ▷ (𝟙 x) :=
  AdjunctionCoherence.counit_naturality_grouped M

example :
    (ρ_ (𝟙 x)).inv ▷ (𝟙 x) ≫ (α_ (𝟙 x) (𝟙 x) (𝟙 x)).hom ≫
        (𝟙 x) ◁ (ρ_ (𝟙 x)).hom =
      (λ_ (𝟙 x)).hom ≫ (ρ_ (𝟙 x)).inv :=
  AdjunctionCoherence.identity_triangle

example :
    (ρ_ (𝟙 x)).inv ▷ (𝟙 x) ≫
        ((α_ (𝟙 x) (𝟙 x) (𝟙 x)).hom ≫ 𝟙 (𝟙 x) ▷ ((𝟙 x) ≫ (𝟙 x))) ≫
        (𝟙 x) ◁ (ρ_ (𝟙 x)).hom =
      (λ_ (𝟙 x)).hom ≫ (ρ_ (𝟙 x)).inv :=
  AdjunctionCoherence.identity_triangle_padded
