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

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Naturality of bicategorical mates in the vertical arrows

The native mates equivalence respects precomposition on the left vertical
arrow and postcomposition on the right vertical arrow.  These statements use
arbitrary adjunctions: no invertibility of their units or counits is assumed.
All three bicategory universe levels remain independent.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- Taking mates carries precomposition of a left-adjoint square to
precomposition of its right-adjoint mate. -/
theorem mateEquiv_precomp
    {PX QX PY QY : B}
    {lX : PX ⟶ QX} {rX : QX ⟶ PX}
    {lY : PY ⟶ QY} {rY : QY ⟶ PY}
    (adjX : lX ⊣ rX) (adjY : lY ⊣ rY)
    {p p' : PX ⟶ PY} (q : QX ⟶ QY)
    (γ : p' ⟶ p) (α : p ≫ lY ⟶ lX ≫ q) :
    mateEquiv adjX adjY ((γ ▷ lY) ≫ α) =
      (rX ◁ γ) ≫ mateEquiv adjX adjY α := by
  have h₂ : adjY.homEquiv₂ ((γ ▷ lY) ≫ α) =
      γ ≫ adjY.homEquiv₂ α := by
    simp only [Adjunction.homEquiv₂_apply, comp_whiskerRight]
    have hA :
        (α_ p' lY rY).inv ≫ ((γ ▷ lY) ▷ rY) =
          (γ ▷ (lY ≫ rY)) ≫ (α_ p lY rY).inv :=
      (associator_inv_naturality_left γ lY rY).symm
    have hU := whisker_exchange γ adjY.unit
    have hR := rightUnitor_inv_naturality γ
    calc
      _ = (ρ_ p').inv ≫ (p' ◁ adjY.unit) ≫
          ((α_ p' lY rY).inv ≫ ((γ ▷ lY) ▷ rY)) ≫
          (α ▷ rY) := by
        simp only [Category.assoc]
      _ = (ρ_ p').inv ≫ (p' ◁ adjY.unit) ≫
          ((γ ▷ (lY ≫ rY)) ≫ (α_ p lY rY).inv) ≫
          (α ▷ rY) :=
        congrArg
          (fun β => (ρ_ p').inv ≫ (p' ◁ adjY.unit) ≫ β ≫ (α ▷ rY)) hA
      _ = (ρ_ p').inv ≫
          ((p' ◁ adjY.unit) ≫ γ ▷ (lY ≫ rY)) ≫
          (α_ p lY rY).inv ≫ (α ▷ rY) := by
        simp only [Category.assoc]
      _ = (ρ_ p').inv ≫
          ((γ ▷ 𝟙 PY) ≫ p ◁ adjY.unit) ≫
          (α_ p lY rY).inv ≫ (α ▷ rY) :=
        congrArg
          (fun β => (ρ_ p').inv ≫ β ≫
            (α_ p lY rY).inv ≫ (α ▷ rY)) hU
      _ = ((ρ_ p').inv ≫ γ ▷ 𝟙 PY) ≫ (p ◁ adjY.unit) ≫
          (α_ p lY rY).inv ≫ (α ▷ rY) := by
        simp only [Category.assoc]
      _ = (γ ≫ (ρ_ p).inv) ≫ (p ◁ adjY.unit) ≫
          (α_ p lY rY).inv ≫ (α ▷ rY) :=
        congrArg
          (fun β => β ≫ (p ◁ adjY.unit) ≫
            (α_ p lY rY).inv ≫ (α ▷ rY)) hR.symm
      _ = _ := by simp only [Category.assoc]
  simp only [mateEquiv_apply]
  rw [h₂]
  simp only [Adjunction.homEquiv₁_apply, whiskerLeft_comp, Category.assoc]

/-- Taking mates carries postcomposition of a left-adjoint square to
postcomposition of its right-adjoint mate. -/
theorem mateEquiv_postcomp
    {PX QX PY QY : B}
    {lX : PX ⟶ QX} {rX : QX ⟶ PX}
    {lY : PY ⟶ QY} {rY : QY ⟶ PY}
    (adjX : lX ⊣ rX) (adjY : lY ⊣ rY)
    (p : PX ⟶ PY) {q q' : QX ⟶ QY}
    (δ : q ⟶ q') (α : p ≫ lY ⟶ lX ≫ q) :
    mateEquiv adjX adjY (α ≫ lX ◁ δ) =
      mateEquiv adjX adjY α ≫ (δ ▷ rY) := by
  have h₁ {h h' : QX ⟶ PY} (ζ : h ⟶ h') (Z : p ⟶ lX ≫ h) :
      adjX.homEquiv₁ (Z ≫ lX ◁ ζ) = adjX.homEquiv₁ Z ≫ ζ := by
    simp only [Adjunction.homEquiv₁_apply, whiskerLeft_comp]
    have hA := associator_inv_naturality_right rX lX ζ
    have hE := whisker_exchange adjX.counit ζ
    have hL := leftUnitor_naturality ζ
    calc
      _ = (rX ◁ Z) ≫
          ((rX ◁ lX ◁ ζ) ≫ (α_ rX lX h').inv) ≫
          (adjX.counit ▷ h') ≫ (λ_ h').hom := by
        simp only [Category.assoc]
      _ = (rX ◁ Z) ≫
          ((α_ rX lX h).inv ≫ (rX ≫ lX) ◁ ζ) ≫
          (adjX.counit ▷ h') ≫ (λ_ h').hom :=
        congrArg
          (fun β => (rX ◁ Z) ≫ β ≫
            (adjX.counit ▷ h') ≫ (λ_ h').hom) hA
      _ = (rX ◁ Z) ≫ (α_ rX lX h).inv ≫
          (((rX ≫ lX) ◁ ζ) ≫ (adjX.counit ▷ h')) ≫
          (λ_ h').hom := by
        simp only [Category.assoc]
      _ = (rX ◁ Z) ≫ (α_ rX lX h).inv ≫
          ((adjX.counit ▷ h) ≫ 𝟙 QX ◁ ζ) ≫ (λ_ h').hom :=
        congrArg
          (fun β => (rX ◁ Z) ≫ (α_ rX lX h).inv ≫
            β ≫ (λ_ h').hom) hE
      _ = (rX ◁ Z) ≫ (α_ rX lX h).inv ≫
          (adjX.counit ▷ h) ≫ ((𝟙 QX ◁ ζ) ≫ (λ_ h').hom) := by
        simp only [Category.assoc]
      _ = (rX ◁ Z) ≫ (α_ rX lX h).inv ≫
          (adjX.counit ▷ h) ≫ ((λ_ h).hom ≫ ζ) :=
        congrArg
          (fun β => (rX ◁ Z) ≫ (α_ rX lX h).inv ≫
            (adjX.counit ▷ h) ≫ β) hL
      _ = _ := by simp only [Category.assoc]
  have h₂ : adjY.homEquiv₂ (α ≫ lX ◁ δ) =
      adjY.homEquiv₂ α ≫ ((lX ◁ δ) ▷ rY) := by
    simp only [Adjunction.homEquiv₂_apply, comp_whiskerRight, Category.assoc]
  have hArg :
      adjY.homEquiv₂ (α ≫ lX ◁ δ) ≫ (α_ lX q' rY).hom =
        (adjY.homEquiv₂ α ≫ (α_ lX q rY).hom) ≫
          lX ◁ (δ ▷ rY) := by
    calc
      _ = (adjY.homEquiv₂ α ≫ ((lX ◁ δ) ▷ rY)) ≫
          (α_ lX q' rY).hom :=
        congrArg (fun β => β ≫ (α_ lX q' rY).hom) h₂
      _ = adjY.homEquiv₂ α ≫
          (((lX ◁ δ) ▷ rY) ≫ (α_ lX q' rY).hom) :=
        Category.assoc _ _ _
      _ = adjY.homEquiv₂ α ≫
          ((α_ lX q rY).hom ≫ lX ◁ (δ ▷ rY)) :=
        congrArg (fun β => adjY.homEquiv₂ α ≫ β)
          (associator_naturality_middle lX δ rY)
      _ = _ := (Category.assoc _ _ _).symm
  simp only [mateEquiv_apply]
  calc
    _ = adjX.homEquiv₁
        ((adjY.homEquiv₂ α ≫ (α_ lX q rY).hom) ≫
          lX ◁ (δ ▷ rY)) :=
      congrArg adjX.homEquiv₁ hArg
    _ = _ := h₁ (δ ▷ rY)
      (adjY.homEquiv₂ α ≫ (α_ lX q rY).hom)

end CategoryTheory.Bicategory
