/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Operations
public import Mathlib.CategoryTheory.Bicategory.Opposites

/-!
# The original adjunction reversed in the opposite bicategory

Opposite reverses one-cells and preserves the direction of two-cells.
An actual adjunction f left-adjoint to g consequently gives g.op
left-adjoint to f.op, with the original unit and counit mapped by op2.
The two native triangle laws exchange roles under the same reversal.
No new inverse carrier, equivalence choice or compatibility law is used.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.Adjunction

open _root_.CategoryTheory.Category _root_.CategoryTheory.Bicategory _root_.Opposite
open _root_.Bicategory.Opposite

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- The native opposite two-cell wrapper is injective in its original component. -/
private theorem oppositeCell_injective {x y : Bᵒᵖ} {p q : x ⟶ y}
    {η θ : p ⟶ q} (h : η.unop2 = θ.unop2) : η = θ := by
  cases η
  cases θ
  cases h
  rfl

/-- Reverse the original adjunction with the same actual unit, counit and triangle maps. -/
def op1 (J : f ⊣ g) : g.op ⊣ f.op where
  unit := _root_.Bicategory.Opposite.op2 J.unit
  counit := _root_.Bicategory.Opposite.op2 J.counit
  left_triangle := by
    apply oppositeCell_injective
    simpa [leftZigzag, rightZigzag, bicategoricalComp] using J.right_triangle
  right_triangle := by
    apply oppositeCell_injective
    simpa [leftZigzag, rightZigzag, bicategoricalComp] using J.left_triangle

/-- The original actual unit is recovered literally from the reversed adjunction. -/
theorem op1_unit (J : f ⊣ g) : (op1 J).unit.unop2 = J.unit := rfl

/-- The independently specified original counit is likewise recovered literally. -/
theorem op1_counit (J : f ⊣ g) : (op1 J).counit.unop2 = J.counit := rfl

section Composition

variable {c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}

/-- Opposite preserves the actual composite unit, with the original adjunction order. -/
theorem op1_comp_unit (J₁ : f₁ ⊣ g₁) (J₂ : f₂ ⊣ g₂) :
    (op1 (J₁.comp J₂)).unit = ((op1 J₁).comp (op1 J₂)).unit := by
  apply oppositeCell_injective
  have hRight := congrArg
    (fun η : 𝟙 (op a) ⟶ (g₁.op ≫ g₂.op) ≫ (f₂.op ≫ f₁.op) => η.unop2)
    (compUnit_eq_explicit (op1 J₁) (op1 J₂))
  simp [op1] at hRight
  calc
    (op1 (J₁.comp J₂)).unit.unop2 =
        J₁.unit ≫ f₁ ◁ (λ_ g₁).inv ≫ f₁ ◁ (J₂.unit ▷ g₁) ≫
          f₁ ◁ (α_ f₂ g₂ g₁).hom ≫ (α_ f₁ f₂ (g₂ ≫ g₁)).inv := by
      change compUnit J₁ J₂ = _
      exact compUnit_eq_explicit J₁ J₂
    _ = ((op1 J₁).comp (op1 J₂)).unit.unop2 := hRight.symm

/-- Its independent composite counit retains the same two original caps and order. -/
theorem op1_comp_counit (J₁ : f₁ ⊣ g₁) (J₂ : f₂ ⊣ g₂) :
    (op1 (J₁.comp J₂)).counit = ((op1 J₁).comp (op1 J₂)).counit := by
  apply oppositeCell_injective
  have hRight := congrArg
    (fun η : (f₂.op ≫ f₁.op) ≫ (g₁.op ≫ g₂.op) ⟶ 𝟙 (op c) => η.unop2)
    (compCounit_eq_explicit (op1 J₁) (op1 J₂))
  simp [op1] at hRight
  calc
    (op1 (J₁.comp J₂)).counit.unop2 =
        (α_ g₂ g₁ (f₁ ≫ f₂)).hom ≫ g₂ ◁ (α_ g₁ f₁ f₂).inv ≫
          g₂ ◁ (J₁.counit ▷ f₂) ≫ g₂ ◁ (λ_ f₂).hom ≫ J₂.counit := by
      change compCounit J₁ J₂ = _
      exact compCounit_eq_explicit J₁ J₂
    _ = ((op1 J₁).comp (op1 J₂)).counit.unop2 := hRight.symm

/-- Both actual caps and native triangles identify the whole opposite composite adjunction. -/
theorem op1_comp (J₁ : f₁ ⊣ g₁) (J₂ : f₂ ⊣ g₂) :
    op1 (J₁.comp J₂) = (op1 J₁).comp (op1 J₂) := by
  ext
  · exact op1_comp_unit J₁ J₂
  · exact op1_comp_counit J₁ J₂

end Composition

end CategoryTheory.Bicategory.Adjunction
