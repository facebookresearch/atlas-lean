/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.TrivializationBasic
public import MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.UnitReduction

/-!
# Original cone multiplication is determined by its original unit iso

These are the complete weak-target multiplication, both unit pastings,
association, and morphism multiplication square appearing in the local
coordinate reduction of Hesse–Valentino Theorem 4.3. The original cone's
unit iso is the real input; no multiplication coherence is assumed.
The genuine Nat(Delta,rho) model and its tritransformation bridge are
not constructed or identified with this coordinate calculation.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.IdentityLoop.UnitNormalization

open CategoryTheory Category Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]
  {x y : B} {Theta : x ⟶ x} {ThetaX : x ⟶ x} {ThetaY : y ⟶ y}

/-- The source's right-unit formula constructs the original multiplication. -/
def unitMultiplication (M : Theta ≅ 𝟙 x) : Theta ≫ Theta ≅ Theta :=
  whiskerLeftIso Theta M ≪≫ (ρ_ Theta)

/-- Whole right-unit two-cell readback through the original selected unitor. -/
theorem unitMultiplication_hom (M : Theta ≅ 𝟙 x) :
    (unitMultiplication M).hom = Theta ◁ M.hom ≫ (ρ_ Theta).hom := rfl

/-- The other source unit pasting is proved from the same original iso. -/
theorem unitMultiplication_left (M : Theta ≅ 𝟙 x) :
    unitMultiplication M = whiskerRightIso M Theta ≪≫ (λ_ Theta) := by
  apply Iso.ext
  apply (cancel_mono M.hom).mp
  simpa only [unitMultiplication, compositeTrivialization, Iso.trans_hom,
    Category.assoc] using congrArg Iso.hom (compositeTrivialization_swapped M M)

/-- The source right-unit equation uniquely fixes multiplication. -/
theorem unitMultiplication_unique (M : Theta ≅ 𝟙 x)
    (P : Theta ≫ Theta ≅ Theta)
    (h : P.hom = Theta ◁ M.hom ≫ (ρ_ Theta).hom) : P = unitMultiplication M :=
  Iso.ext h

/-- The complete original associativity pasting follows from those unit formulas. -/
theorem unitMultiplication_associativity (M : Theta ≅ 𝟙 x) :
    whiskerRightIso (unitMultiplication M) Theta ≪≫ unitMultiplication M =
      (α_ Theta Theta Theta) ≪≫
        whiskerLeftIso Theta (unitMultiplication M) ≪≫ unitMultiplication M := by
  calc
    whiskerRightIso (unitMultiplication M) Theta ≪≫ unitMultiplication M =
        (α_ Theta Theta Theta) ≪≫
          whiskerLeftIso Theta (whiskerRightIso M Theta ≪≫ (λ_ Theta)) ≪≫
            unitMultiplication M := by
      apply Iso.ext
      change ((Theta ◁ M.hom ≫ (ρ_ Theta).hom) ▷ Theta) ≫
          Theta ◁ M.hom ≫ (ρ_ Theta).hom =
        (α_ Theta Theta Theta).hom ≫
          Theta ◁ (M.hom ▷ Theta ≫ (λ_ Theta).hom) ≫
            Theta ◁ M.hom ≫ (ρ_ Theta).hom
      simp only [Bicategory.comp_whiskerRight, Bicategory.whisker_assoc,
        ← Bicategory.triangle, Bicategory.whiskerLeft_comp,
        Category.assoc, Iso.inv_hom_id_assoc]
    _ = (α_ Theta Theta Theta) ≪≫
        whiskerLeftIso Theta (unitMultiplication M) ≪≫ unitMultiplication M := by
      rw [← unitMultiplication_left M]

/-- A unit-compatible morphism comparison respects multiplication after one step. -/
theorem unitNaturalityIso_multiplication_step
    (Mx : ThetaX ≅ 𝟙 x) (My : ThetaY ≅ 𝟙 y) (f : x ⟶ y) :
    (Bicategory.unitNaturalityIso f Mx My).inv ▷ ThetaY ≫
        (α_ f ThetaY ThetaY).hom ≫ f ◁ (unitMultiplication My).hom =
      (α_ ThetaX f ThetaY).hom ≫
        Mx.hom ▷ (f ≫ ThetaY) ≫ (λ_ (f ≫ ThetaY)).hom := by
  calc
    (Bicategory.unitNaturalityIso f Mx My).inv ▷ ThetaY ≫
        (α_ f ThetaY ThetaY).hom ≫ f ◁ (unitMultiplication My).hom =
        ((Bicategory.unitNaturalityIso f Mx My).inv ≫
          f ◁ My.hom ≫ (ρ_ f).hom) ▷ ThetaY := by
      rw [unitMultiplication_left My]
      change (Bicategory.unitNaturalityIso f Mx My).inv ▷ ThetaY ≫
          (α_ f ThetaY ThetaY).hom ≫
          f ◁ (My.hom ▷ ThetaY ≫ (λ_ ThetaY).hom) =
        ((Bicategory.unitNaturalityIso f Mx My).inv ≫ f ◁ My.hom ≫ (ρ_ f).hom) ▷ ThetaY
      simp only [Bicategory.comp_whiskerRight, Bicategory.whisker_assoc,
        ← Bicategory.triangle, Bicategory.whiskerLeft_comp,
        Category.assoc, Iso.inv_hom_id_assoc]
    _ = (Mx.hom ▷ f ≫ (λ_ f).hom) ▷ ThetaY := by
      rw [unitNaturalityIso_unit]
    _ = (α_ ThetaX f ThetaY).hom ≫
        Mx.hom ▷ (f ≫ ThetaY) ≫ (λ_ (f ≫ ThetaY)).hom := by
      simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerRight_comp,
        Bicategory.leftUnitor_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- Full weak-target morphism multiplication square, with every original comparison. -/
theorem unitNaturalityIso_multiplication
    (Mx : ThetaX ≅ 𝟙 x) (My : ThetaY ≅ 𝟙 y) (f : x ⟶ y) :
    (α_ ThetaX ThetaX f).hom ≫ ThetaX ◁ (Bicategory.unitNaturalityIso f Mx My).inv ≫
        (α_ ThetaX f ThetaY).inv ≫ (Bicategory.unitNaturalityIso f Mx My).inv ▷ ThetaY ≫
        (α_ f ThetaY ThetaY).hom ≫ f ◁ (unitMultiplication My).hom =
      (unitMultiplication Mx).hom ▷ f ≫ (Bicategory.unitNaturalityIso f Mx My).inv := by
  let m : ThetaX ≫ f ≅ f ≫ ThetaY := (Bicategory.unitNaturalityIso f Mx My).symm
  calc
    (α_ ThetaX ThetaX f).hom ≫ ThetaX ◁ m.hom ≫
        (α_ ThetaX f ThetaY).inv ≫ m.hom ▷ ThetaY ≫
        (α_ f ThetaY ThetaY).hom ≫ f ◁ (unitMultiplication My).hom =
        (α_ ThetaX ThetaX f).hom ≫
          (ThetaX ◁ m.hom ≫ Mx.hom ▷ (f ≫ ThetaY)) ≫
            (λ_ (f ≫ ThetaY)).hom := by
      have hs := unitNaturalityIso_multiplication_step Mx My f
      change m.hom ▷ ThetaY ≫ (α_ f ThetaY ThetaY).hom ≫
        f ◁ (unitMultiplication My).hom = _ at hs
      simp only [Category.assoc]
      rw [hs]
      simp only [Iso.inv_hom_id_assoc]
    _ = (α_ ThetaX ThetaX f).hom ≫
        (Mx.hom ▷ (ThetaX ≫ f) ≫ (𝟙 x) ◁ m.hom) ≫
          (λ_ (f ≫ ThetaY)).hom := by
      rw [← Bicategory.whisker_exchange Mx.hom m.hom]
    _ = (unitMultiplication Mx).hom ▷ f ≫ m.hom := by
      rw [unitMultiplication_left Mx]
      change (α_ ThetaX ThetaX f).hom ≫
          (Mx.hom ▷ (ThetaX ≫ f) ≫ (𝟙 x) ◁ m.hom) ≫
            (λ_ (f ≫ ThetaY)).hom =
        (Mx.hom ▷ ThetaX ≫ (λ_ ThetaX).hom) ▷ f ≫ m.hom
      simp only [Category.assoc]
      rw [Bicategory.leftUnitor_naturality m.hom]
      simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerRight_comp,
        Bicategory.leftUnitor_comp, Category.assoc, Iso.hom_inv_id_assoc]

end CategoryTheory.Bicategory.IdentityLoop.UnitNormalization
