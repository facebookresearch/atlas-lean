/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import MathlibExt.CategoryTheory.Tricategory.Basic

/-!
# Braided delooping foundation

For an ordinary braided monoidal category `C`, this module builds the first
dependency layer of its one-object/one-1-cell tricategorical delooping:
carrier, quiver, hom bicategory via the `MonoidalSingleObj` pattern, and
`TricategoryStruct` with composition pseudofunctor tensoring 2-cells and
3-cells. The composition tensorator (`mapComp`) is the canonical middle-four
interchange isomorphism for the tensor product, whose hom is exactly
`MonoidalCategory.tensorμ` and whose inv is exactly `MonoidalCategory.tensorδ`,
hence containing the supplied braiding `β_`. It is not *chosen* as `Iso.refl`.

Mathematical source: Eugenia Cheng and Nick Gurski, *The periodic table of
n-categories for low dimensions II: degenerate tricategories*,
Cahiers de Topologie et Géométrie Différentielle Catégoriques 52(2) (2011),
82--125, arXiv:0706.2307, Numdam `CTGDC_2011__52_2_82_0`. Section 2.4,
pp. 110--111 introduces in prose the converse delooping functor from a braided
monoidal category to a doubly-degenerate tricategory, with the tensorator given
by the braiding; Theorem 2.15 states `UF` is the identity, while Theorem 2.16
states `U` is locally full but not locally faithful. The braiding theory used
there is that of
André Joyal and Ross Street, *Braided Tensor Categories*, Advances in
Mathematics 102(1) (1993), 20--78, DOI `10.1006/aima.1993.1055`.

This file defines only the `TricategoryStruct` layer (carrier, hom
bicategory, unit 1-cell, composition pseudofunctor and its laws). Later
`TricategoryData`, `TricategoryCells`, and `Tricategory` instances are
deliberately not defined here.

## Main definitions

* `BraidedDeloop C` — one-object carrier (opaque `Unit`, following `MonoidalSingleObj`).
* `middleFourIso` — canonical middle-four isomorphism
  `(X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ≅ (X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂)` with hom `tensorμ`
  and inv `tensorδ`, containing `β_ X₂ Y₁`.
* `braidedComp` — composition pseudofunctor for the delooping.
* `TricategoryStruct (BraidedDeloop C)` instance.
-/

@[expose] public section

namespace CategoryTheory

open Category MonoidalCategory

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]

/-- One-object carrier for the braided delooping, following `MonoidalSingleObj`. -/
@[nolint unusedArguments]
def BraidedDeloop (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] :=
  Unit
deriving Inhabited

/-- Quiver with the single 1-cell `MonoidalSingleObj C`. -/
instance braidedDeloopQuiver : Quiver (BraidedDeloop C) where
  Hom _ _ := MonoidalSingleObj C

/-- Hom bicategory on the single 1-cell, via the `MonoidalSingleObj` pattern. -/
instance braidedDeloopHomBicategory (a b : BraidedDeloop C) :
    Bicategory (a ⟶ b) :=
  inferInstanceAs (Bicategory (MonoidalSingleObj C))

/-- Canonical middle-four isomorphism containing the braiding.

It is defined with hom `MonoidalCategory.tensorμ` and inv
`MonoidalCategory.tensorδ`, hence containing `β_ X₂ Y₁` by the definition
of `tensorμ`. It is not *chosen* as `Iso.refl`.
-/
def middleFourIso (X₁ X₂ Y₁ Y₂ : C) :
    (X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ≅ (X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂) where
  hom := MonoidalCategory.tensorμ X₁ X₂ Y₁ Y₂
  inv := MonoidalCategory.tensorδ X₁ X₂ Y₁ Y₂
  hom_inv_id := MonoidalCategory.tensorμ_tensorδ _ _ _ _
  inv_hom_id := MonoidalCategory.tensorδ_tensorμ _ _ _ _

/-- Hom-component projection of `middleFourIso` onto `tensorμ`. -/
theorem middleFourIso_hom (X₁ X₂ Y₁ Y₂ : C) :
    (middleFourIso C X₁ X₂ Y₁ Y₂).hom =
      MonoidalCategory.tensorμ X₁ X₂ Y₁ Y₂ := rfl

/-- Inv-component projection of `middleFourIso` onto `tensorδ`. -/
theorem middleFourIso_inv (X₁ X₂ Y₁ Y₂ : C) :
    (middleFourIso C X₁ X₂ Y₁ Y₂).inv =
      MonoidalCategory.tensorδ X₁ X₂ Y₁ Y₂ := rfl

/-- The braiding factor occurs in the tensorator by construction. -/
theorem middleFourIso_hom_contains_braiding (X₁ X₂ Y₁ Y₂ : C) :
    (middleFourIso C X₁ X₂ Y₁ Y₂).hom =
      (α_ X₁ X₂ (Y₁ ⊗ Y₂)).hom ≫
        X₁ ◁ (α_ X₂ Y₁ Y₂).inv ≫
          X₁ ◁ ((BraidedCategory.braiding X₂ Y₁).hom ▷ Y₂) ≫
            X₁ ◁ (α_ Y₁ X₂ Y₂).hom ≫
              (α_ X₁ Y₁ (X₂ ⊗ Y₂)).inv := rfl

/-- Inv-component expansion of `middleFourIso`, exposing the inverse braiding. -/
theorem middleFourIso_inv_eq (X₁ X₂ Y₁ Y₂ : C) :
    (middleFourIso C X₁ X₂ Y₁ Y₂).inv =
      (α_ X₁ Y₁ (X₂ ⊗ Y₂)).hom ≫
        X₁ ◁ (α_ Y₁ X₂ Y₂).inv ≫
          X₁ ◁ ((BraidedCategory.braiding X₂ Y₁).inv ▷ Y₂) ≫
            X₁ ◁ (α_ X₂ Y₁ Y₂).hom ≫
              (α_ X₁ X₂ (Y₁ ⊗ Y₂)).inv := rfl

/-- Composition pseudofunctor: 2-cells by tensor, 3-cells by tensor on morphisms. -/
def braidedComp {a b c : BraidedDeloop C} :
    Pseudofunctor ((a ⟶ b) × (b ⟶ c)) (a ⟶ c) where
  obj _ := Unit.unit
  map p := p.1 ⊗ p.2
  map₂ f := f.1 ⊗ₘ f.2
  map₂_id p := by
    rcases p with ⟨X, Y⟩
    simp only
    exact MonoidalCategory.id_tensorHom_id X Y
  map₂_comp f g := by
    rcases f with ⟨f₁, f₂⟩
    rcases g with ⟨g₁, g₂⟩
    simp only
    exact (MonoidalCategory.tensorHom_comp_tensorHom f₁ f₂ g₁ g₂).symm
  mapId _ := λ_ (𝟙_ C)
  mapComp f g := middleFourIso C f.1 g.1 f.2 g.2
  map₂_whisker_left f g h η := by
    rcases f with ⟨X₁, Y₁⟩
    rcases g with ⟨X₂, Y₂⟩
    rcases h with ⟨X₃, Y₃⟩
    rcases η with ⟨u, v⟩
    dsimp only at u v
    change (X₁ ◁ u) ⊗ₘ (Y₁ ◁ v) =
      (middleFourIso C X₁ X₂ Y₁ Y₂).hom ≫
        (X₁ ⊗ Y₁) ◁ (u ⊗ₘ v) ≫ (middleFourIso C X₁ X₃ Y₁ Y₃).inv
    rw [middleFourIso_hom, middleFourIso_inv]
    have hNat := MonoidalCategory.tensorμ_natural (𝟙 X₁) u (𝟙 Y₁) v
    have hLHS : ((𝟙 X₁ ⊗ₘ u) ⊗ₘ (𝟙 Y₁ ⊗ₘ v)) = (X₁ ◁ u) ⊗ₘ (Y₁ ◁ v) := by
      simp only [← MonoidalCategory.id_tensorHom]
    have hMid : ((𝟙 X₁ ⊗ₘ 𝟙 Y₁) ⊗ₘ (u ⊗ₘ v)) = (X₁ ⊗ Y₁) ◁ (u ⊗ₘ v) := by
      simp only [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom_id]
    have hNat' : ((X₁ ◁ u) ⊗ₘ (Y₁ ◁ v)) ≫
        MonoidalCategory.tensorμ X₁ X₃ Y₁ Y₃ =
        MonoidalCategory.tensorμ X₁ X₂ Y₁ Y₂ ≫ ((X₁ ⊗ Y₁) ◁ (u ⊗ₘ v)) := by
      conv_lhs => rw [← hLHS]
      conv_rhs => rw [← hMid]
      exact hNat
    calc (X₁ ◁ u) ⊗ₘ (Y₁ ◁ v)
        = ((X₁ ◁ u) ⊗ₘ (Y₁ ◁ v)) ≫ 𝟙 _ := by rw [Category.comp_id]
      _ = ((X₁ ◁ u) ⊗ₘ (Y₁ ◁ v)) ≫
            (MonoidalCategory.tensorμ X₁ X₃ Y₁ Y₃ ≫
              MonoidalCategory.tensorδ X₁ X₃ Y₁ Y₃) := by
          rw [MonoidalCategory.tensorμ_tensorδ]
      _ = (((X₁ ◁ u) ⊗ₘ (Y₁ ◁ v)) ≫
              MonoidalCategory.tensorμ X₁ X₃ Y₁ Y₃) ≫
            MonoidalCategory.tensorδ X₁ X₃ Y₁ Y₃ := by
          rw [Category.assoc]
      _ = (MonoidalCategory.tensorμ X₁ X₂ Y₁ Y₂ ≫
              ((X₁ ⊗ Y₁) ◁ (u ⊗ₘ v))) ≫
            MonoidalCategory.tensorδ X₁ X₃ Y₁ Y₃ := by
          rw [hNat']
      _ = MonoidalCategory.tensorμ X₁ X₂ Y₁ Y₂ ≫
            ((X₁ ⊗ Y₁) ◁ (u ⊗ₘ v)) ≫
              MonoidalCategory.tensorδ X₁ X₃ Y₁ Y₃ := by
          rw [← Category.assoc]
  map₂_whisker_right {a b c f g} η h := by
    rcases f with ⟨X₁, Y₁⟩
    rcases g with ⟨X₂, Y₂⟩
    rcases η with ⟨u, v⟩
    rcases h with ⟨X₃, Y₃⟩
    dsimp only at u v
    change (u ▷ X₃) ⊗ₘ (v ▷ Y₃) =
      (middleFourIso C X₁ X₃ Y₁ Y₃).hom ≫
        ((u ⊗ₘ v) ▷ (X₃ ⊗ Y₃)) ≫ (middleFourIso C X₂ X₃ Y₂ Y₃).inv
    rw [middleFourIso_hom, middleFourIso_inv]
    have hNat := MonoidalCategory.tensorμ_natural u (𝟙 X₃) v (𝟙 Y₃)
    have hLHS : ((u ⊗ₘ 𝟙 X₃) ⊗ₘ (v ⊗ₘ 𝟙 Y₃)) = (u ▷ X₃) ⊗ₘ (v ▷ Y₃) := by
      simp only [← MonoidalCategory.tensorHom_id]
    have hMid : ((u ⊗ₘ v) ⊗ₘ (𝟙 X₃ ⊗ₘ 𝟙 Y₃)) = (u ⊗ₘ v) ▷ (X₃ ⊗ Y₃) := by
      simp only [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom_id]
    have hNat' : ((u ▷ X₃) ⊗ₘ (v ▷ Y₃)) ≫
        MonoidalCategory.tensorμ X₂ X₃ Y₂ Y₃ =
        MonoidalCategory.tensorμ X₁ X₃ Y₁ Y₃ ≫ (((u ⊗ₘ v) ▷ (X₃ ⊗ Y₃))) := by
      conv_lhs => rw [← hLHS]
      conv_rhs => rw [← hMid]
      exact hNat
    calc (u ▷ X₃) ⊗ₘ (v ▷ Y₃)
        = ((u ▷ X₃) ⊗ₘ (v ▷ Y₃)) ≫ 𝟙 _ := by rw [Category.comp_id]
      _ = ((u ▷ X₃) ⊗ₘ (v ▷ Y₃)) ≫
            (MonoidalCategory.tensorμ X₂ X₃ Y₂ Y₃ ≫
              MonoidalCategory.tensorδ X₂ X₃ Y₂ Y₃) := by
          rw [MonoidalCategory.tensorμ_tensorδ]
      _ = (((u ▷ X₃) ⊗ₘ (v ▷ Y₃)) ≫
              MonoidalCategory.tensorμ X₂ X₃ Y₂ Y₃) ≫
            MonoidalCategory.tensorδ X₂ X₃ Y₂ Y₃ := by
          rw [Category.assoc]
      _ = (MonoidalCategory.tensorμ X₁ X₃ Y₁ Y₃ ≫
              (((u ⊗ₘ v) ▷ (X₃ ⊗ Y₃)))) ≫
            MonoidalCategory.tensorδ X₂ X₃ Y₂ Y₃ := by
          rw [hNat']
      _ = MonoidalCategory.tensorμ X₁ X₃ Y₁ Y₃ ≫
            (((u ⊗ₘ v) ▷ (X₃ ⊗ Y₃))) ≫
              MonoidalCategory.tensorδ X₂ X₃ Y₂ Y₃ := by
          rw [← Category.assoc]
  map₂_associator f g h := by
    rcases f with ⟨X₁, Y₁⟩
    rcases g with ⟨X₂, Y₂⟩
    rcases h with ⟨X₃, Y₃⟩
    change (α_ X₁ X₂ X₃).hom ⊗ₘ (α_ Y₁ Y₂ Y₃).hom =
      (middleFourIso C (X₁ ⊗ X₂) X₃ (Y₁ ⊗ Y₂) Y₃).hom ≫
        ((middleFourIso C X₁ X₂ Y₁ Y₂).hom ▷ (X₃ ⊗ Y₃)) ≫
          (α_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) (X₃ ⊗ Y₃)).hom ≫
            (X₁ ⊗ Y₁) ◁ (middleFourIso C X₂ X₃ Y₂ Y₃).inv ≫
              (middleFourIso C X₁ (X₂ ⊗ X₃) Y₁ (Y₂ ⊗ Y₃)).inv
    simp only [middleFourIso_hom, middleFourIso_inv]
    have hAssocK := MonoidalCategory.associator_monoidal_assoc X₁ X₂ X₃ Y₁ Y₂ Y₃
      (((X₁ ⊗ Y₁) ◁ MonoidalCategory.tensorδ X₂ X₃ Y₂ Y₃) ≫
        MonoidalCategory.tensorδ X₁ (X₂ ⊗ X₃) Y₁ (Y₂ ⊗ Y₃))
    have hDassoc : ((X₁ ⊗ Y₁) ◁ MonoidalCategory.tensorμ X₂ X₃ Y₂ Y₃) ≫
        ((X₁ ⊗ Y₁) ◁ MonoidalCategory.tensorδ X₂ X₃ Y₂ Y₃) ≫
          MonoidalCategory.tensorδ X₁ (X₂ ⊗ X₃) Y₁ (Y₂ ⊗ Y₃) =
        MonoidalCategory.tensorδ X₁ (X₂ ⊗ X₃) Y₁ (Y₂ ⊗ Y₃) := by
      simp only [← middleFourIso_hom, ← middleFourIso_inv,
        MonoidalCategory.whiskerLeft_hom_inv_assoc]
    have hE : MonoidalCategory.tensorμ X₁ (X₂ ⊗ X₃) Y₁ (Y₂ ⊗ Y₃) ≫
        MonoidalCategory.tensorδ X₁ (X₂ ⊗ X₃) Y₁ (Y₂ ⊗ Y₃) = 𝟙 _ :=
      MonoidalCategory.tensorμ_tensorδ _ _ _ _
    have hCancelK : ((α_ X₁ X₂ X₃).hom ⊗ₘ (α_ Y₁ Y₂ Y₃).hom) ≫
        MonoidalCategory.tensorμ X₁ (X₂ ⊗ X₃) Y₁ (Y₂ ⊗ Y₃) ≫
          ((X₁ ⊗ Y₁) ◁ MonoidalCategory.tensorμ X₂ X₃ Y₂ Y₃) ≫
            ((X₁ ⊗ Y₁) ◁ MonoidalCategory.tensorδ X₂ X₃ Y₂ Y₃) ≫
              MonoidalCategory.tensorδ X₁ (X₂ ⊗ X₃) Y₁ (Y₂ ⊗ Y₃) =
        (α_ X₁ X₂ X₃).hom ⊗ₘ (α_ Y₁ Y₂ Y₃).hom := by
      calc ((α_ X₁ X₂ X₃).hom ⊗ₘ (α_ Y₁ Y₂ Y₃).hom) ≫
              MonoidalCategory.tensorμ X₁ (X₂ ⊗ X₃) Y₁ (Y₂ ⊗ Y₃) ≫
                ((X₁ ⊗ Y₁) ◁ MonoidalCategory.tensorμ X₂ X₃ Y₂ Y₃) ≫
                  ((X₁ ⊗ Y₁) ◁ MonoidalCategory.tensorδ X₂ X₃ Y₂ Y₃) ≫
                    MonoidalCategory.tensorδ X₁ (X₂ ⊗ X₃) Y₁ (Y₂ ⊗ Y₃)
          = ((α_ X₁ X₂ X₃).hom ⊗ₘ (α_ Y₁ Y₂ Y₃).hom) ≫
              MonoidalCategory.tensorμ X₁ (X₂ ⊗ X₃) Y₁ (Y₂ ⊗ Y₃) ≫
                MonoidalCategory.tensorδ X₁ (X₂ ⊗ X₃) Y₁ (Y₂ ⊗ Y₃) := by
            rw [hDassoc]
        _ = (α_ X₁ X₂ X₃).hom ⊗ₘ (α_ Y₁ Y₂ Y₃).hom := by
            rw [hE, Category.comp_id]
    have hRHS : MonoidalCategory.tensorμ (X₁ ⊗ X₂) X₃ (Y₁ ⊗ Y₂) Y₃ ≫
        (MonoidalCategory.tensorμ X₁ X₂ Y₁ Y₂ ▷ (X₃ ⊗ Y₃)) ≫
          (α_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) (X₃ ⊗ Y₃)).hom ≫
            ((X₁ ⊗ Y₁) ◁ MonoidalCategory.tensorδ X₂ X₃ Y₂ Y₃) ≫
              MonoidalCategory.tensorδ X₁ (X₂ ⊗ X₃) Y₁ (Y₂ ⊗ Y₃) =
        (α_ X₁ X₂ X₃).hom ⊗ₘ (α_ Y₁ Y₂ Y₃).hom :=
      hAssocK.trans hCancelK
    exact hRHS.symm
  map₂_left_unitor f := by
    rcases f with ⟨X, Y⟩
    dsimp only
    change (λ_ X).hom ⊗ₘ (λ_ Y).hom =
      (middleFourIso C (𝟙_ C) X (𝟙_ C) Y).hom ≫
        ((λ_ (𝟙_ C)).hom ▷ (X ⊗ Y)) ≫ (λ_ (X ⊗ Y)).hom
    rw [middleFourIso_hom]
    exact MonoidalCategory.leftUnitor_monoidal X Y
  map₂_right_unitor f := by
    rcases f with ⟨X, Y⟩
    dsimp only
    change (ρ_ X).hom ⊗ₘ (ρ_ Y).hom =
      (middleFourIso C X (𝟙_ C) Y (𝟙_ C)).hom ≫
        ((X ⊗ Y) ◁ (λ_ (𝟙_ C)).hom) ≫ (ρ_ (X ⊗ Y)).hom
    rw [middleFourIso_hom]
    exact MonoidalCategory.rightUnitor_monoidal X Y

/-- Object projection of the composition pseudofunctor (always the unique 1-cell). -/
theorem braidedComp_obj {a b c : BraidedDeloop C} (p : (a ⟶ b) × (b ⟶ c)) :
    (braidedComp (C := C)).obj p = Unit.unit := rfl

/-- 2-cell projection: composition tensors 2-cells.

Here `X Y` are 1-cells (objects of the product bicategory) and `p : X ⟶ Y`
is a pair of 2-cells, i.e. a pair of objects of `C`. -/
theorem braidedComp_map {a b c : BraidedDeloop C}
    {X Y : (a ⟶ b) × (b ⟶ c)} (p : X ⟶ Y) :
    (braidedComp (C := C)).map p = p.1 ⊗ p.2 := rfl

/-- 3-cell projection: composition tensors 3-cells. -/
theorem braidedComp_map₂ {a b c : BraidedDeloop C}
    {X Y : (a ⟶ b) × (b ⟶ c)} {p q : X ⟶ Y} (f : p ⟶ q) :
    (braidedComp (C := C)).map₂ f = f.1 ⊗ₘ f.2 := rfl

/-- Tensorator projection: the `mapComp` hom is the explicit middle-four
isomorphism containing `β_`. Directly testable. -/
theorem braidedComp_mapComp_hom_explicit {a b c : BraidedDeloop C}
    {X Y Z : (a ⟶ b) × (b ⟶ c)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((braidedComp (C := C)).mapComp f g).hom =
      (middleFourIso C f.1 g.1 f.2 g.2).hom := rfl

theorem braidedComp_mapComp_hom_formula
    {a b c : BraidedDeloop C} {X Y Z : (a ⟶ b) × (b ⟶ c)}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((braidedComp (C := C)).mapComp f g).hom =
      (α_ f.1 g.1 (f.2 ⊗ g.2)).hom ≫
        f.1 ◁ (α_ g.1 f.2 g.2).inv ≫
          f.1 ◁ ((BraidedCategory.braiding g.1 f.2).hom ▷ g.2) ≫
            f.1 ◁ (α_ f.2 g.1 g.2).hom ≫
              (α_ f.1 f.2 (g.1 ⊗ g.2)).inv :=
  (braidedComp_mapComp_hom_explicit (C := C) f g).trans
    (middleFourIso_hom_contains_braiding (C := C) f.1 g.1 f.2 g.2)

/-- `TricategoryStruct` layer for the braided delooping. -/
instance braidedDeloopTricategoryStruct : TricategoryStruct (BraidedDeloop C) where
  homBicategory _ _ := inferInstanceAs (Bicategory (MonoidalSingleObj C))
  id' _ := MonoidalSingleObj.star C
  comp' := braidedComp C

end CategoryTheory
