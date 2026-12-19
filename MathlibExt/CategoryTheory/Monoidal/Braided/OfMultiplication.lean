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

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Generic braiding from a source-faithful monoidal multiplication

Given a monoidal multiplication `M : C × C ⥤ C` with unit comparisons
`L : M(I,-) ≅ 𝟭` and `R : M(-,I) ≅ 𝟭`, Joyal–Street multiplication-to-braiding
constructs comparison isos `A X Y : X ⊗ Y ≅ M(X,Y)` and `B X Y : X ⊗ Y ≅ M(Y,X)`
and a braiding candidate `β X Y := B X Y ≪≫ (A Y X).symm`.

This file provides the reusable bifunctor braiding iso
`multiplicationBraiding : curriedTensor C ≅ (curriedTensor C).flip`
with its fully expanded six-factor hom, plus the two-law constructor
`BraidedCategory.ofMultiplication` returning `BraidedCategory C` whose braiding is
definitionally `multiplicationBraiding`. The constructor takes the two explicit
canonical tensor compatibility equations `L_tensor` and `R_tensor` and
proves both hexagon identities inline against `M` lax associativity (and inverse),
using private helpers only for splitting/bridge steps; `ofMultiplication_braiding_hom`
exposes the same six-factor hom.

Mathematical strategy follows pinned primary sources (strategy only; all Lean
claims proved here): Cheng–Gurski *Periodic table II* §2.3 (Corollary 2.9,
Proposition 2.10, Theorem 2.11 and Corollary 2.12) and §2.4 (Proposition 2.14 and Theorems
2.15--2.16, arXiv:0706.2307 numbering) for
the doubly-degenerate/braided correspondence; Joyal–Street *Braided Tensor
Categories* (1993, DOI `10.1006/aima.1993.1055`) for multiplication-to-braiding;
Gordon–Power–Street *Coherence for tricategories* (1995, DOI `10.1090/memo/0558`)
for tricategorical background.

Nonclaims: no symmetry claim, no global instance, no uniqueness claim; the
six-factor braiding orientation is fixed and no additional public API or instance
is provided.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

universe v u

namespace CategoryTheory
namespace BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (M : C × C ⥤ C) [M.Monoidal]
variable (L : Prod.sectR (𝟙_ C) C ⋙ M ≅ 𝟭 C)
variable (R : Prod.sectL C (𝟙_ C) ⋙ M ≅ 𝟭 C)

/-- Unit comparison on the right, retyped to `M`-objects (defeq to `R`). -/
private def RtoM (X : C) : X ≅ M.obj (X, 𝟙_ C) :=
  (R.app X).symm

/-- Unit comparison on the left, retyped to `M`-objects (defeq to `L`). -/
private def LtoM (Y : C) : Y ≅ M.obj (𝟙_ C, Y) :=
  (L.app Y).symm

/-- Forward comparison `X ⊗ Y ≅ M(X,Y)` via `R/L` and the monoidal tensorator. -/
private def compA (X Y : C) : X ⊗ Y ≅ M.obj (X, Y) :=
  (RtoM M R X ⊗ᵢ LtoM M L Y) ≪≫
    Functor.Monoidal.μIso M (X, 𝟙_ C) (𝟙_ C, Y) ≪≫
    M.mapIso ((ρ_ X).prod (λ_ Y))

/-- Swapped comparison `X ⊗ Y ≅ M(Y,X)` via `L/R` and the monoidal tensorator. -/
private def compB (X Y : C) : X ⊗ Y ≅ M.obj (Y, X) :=
  (LtoM M L X ⊗ᵢ RtoM M R Y) ≪≫
    Functor.Monoidal.μIso M (𝟙_ C, X) (Y, 𝟙_ C) ≪≫
    M.mapIso ((λ_ Y).prod (ρ_ X))

/-- Braiding candidate `B X Y ≪≫ (A Y X).symm`. -/
private def candBeta (X Y : C) : X ⊗ Y ≅ Y ⊗ X :=
  compB M L R X Y ≪≫ (compA M L R Y X).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem compA_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (compA M L R X' Y').hom =
      (compA M L R X Y).hom ≫ M.map (f ×ₘ g) := by
  have hR : (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ X').hom = (ρ_ X).hom ≫ f := by
    have h := rightUnitor_naturality f
    simp only [tensorHom_def, whiskerLeft_id, Category.comp_id] at h ⊢
    exact h
  have hL : (𝟙 (𝟙_ C) ⊗ₘ g) ≫ (λ_ Y').hom = (λ_ Y).hom ≫ g := by
    have h := leftUnitor_naturality g
    simp only [tensorHom_def, Category.id_comp, id_whiskerRight] at h ⊢
    exact h
  have hprod :
      (((f ×ₘ 𝟙 (𝟙_ C)) ⊗ₘ (𝟙 (𝟙_ C) ×ₘ g)) ≫
        ((ρ_ X').hom ×ₘ (λ_ Y').hom)) =
      (((ρ_ X).hom ×ₘ (λ_ Y).hom) ≫ (f ×ₘ g)) := by
    ext
    · exact hR
    · exact hL
  have hRL := NatTrans.tensor_naturality R.inv L.inv f g
  have hmu := Functor.LaxMonoidal.μ_natural M (f ×ₘ 𝟙 (𝟙_ C)) (𝟙 (𝟙_ C) ×ₘ g)
  simp only [Functor.id_map, Functor.comp_map, Prod.sectL_map, Prod.sectR_map,
    Prod.sectL_obj, Prod.sectR_obj, Functor.comp_obj, Functor.id_obj] at hRL
  have hRL' : (f ⊗ₘ g) ≫ ((RtoM M R X').hom ⊗ₘ (LtoM M L Y').hom) =
      ((RtoM M R X).hom ⊗ₘ (LtoM M L Y).hom) ≫
        (M.map (f ×ₘ 𝟙 (𝟙_ C)) ⊗ₘ M.map (𝟙 (𝟙_ C) ×ₘ g)) := hRL
  simp only [compA, Iso.trans_hom, tensorIso_hom,
    Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Iso.prod_hom] at ⊢
  slice_lhs 1 2 => rw [hRL']
  slice_lhs 2 3 => rw [hmu]
  slice_lhs 3 4 => rw [← Functor.map_comp]
  rw [hprod]
  slice_lhs 3 4 => rw [Functor.map_comp]
  simp only [Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem compB_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (compB M L R X' Y').hom =
      (compB M L R X Y).hom ≫ M.map (g ×ₘ f) := by
  have hR : (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ X').hom = (ρ_ X).hom ≫ f := by
    have h := rightUnitor_naturality f
    simp only [tensorHom_def, whiskerLeft_id, Category.comp_id] at h ⊢
    exact h
  have hL : (𝟙 (𝟙_ C) ⊗ₘ g) ≫ (λ_ Y').hom = (λ_ Y).hom ≫ g := by
    have h := leftUnitor_naturality g
    simp only [tensorHom_def, Category.id_comp, id_whiskerRight] at h ⊢
    exact h
  have hprodB :
      (((𝟙 (𝟙_ C) ×ₘ f) ⊗ₘ (g ×ₘ 𝟙 (𝟙_ C))) ≫
        ((λ_ Y').hom ×ₘ (ρ_ X').hom)) =
      (((λ_ Y).hom ×ₘ (ρ_ X).hom) ≫ (g ×ₘ f)) := by
    ext
    · exact hL
    · exact hR
  have hLR := NatTrans.tensor_naturality L.inv R.inv f g
  have hmu := Functor.LaxMonoidal.μ_natural M (𝟙 (𝟙_ C) ×ₘ f) (g ×ₘ 𝟙 (𝟙_ C))
  simp only [Functor.id_map, Functor.comp_map, Prod.sectL_map, Prod.sectR_map,
    Prod.sectL_obj, Prod.sectR_obj, Functor.comp_obj, Functor.id_obj] at hLR
  have hLR' : (f ⊗ₘ g) ≫ ((LtoM M L X').hom ⊗ₘ (RtoM M R Y').hom) =
      ((LtoM M L X).hom ⊗ₘ (RtoM M R Y).hom) ≫
        (M.map (𝟙 (𝟙_ C) ×ₘ f) ⊗ₘ M.map (g ×ₘ 𝟙 (𝟙_ C))) := hLR
  simp only [compB, Iso.trans_hom, tensorIso_hom,
    Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Iso.prod_hom] at ⊢
  slice_lhs 1 2 => rw [hLR']
  slice_lhs 2 3 => rw [hmu]
  slice_lhs 3 4 => rw [← Functor.map_comp]
  rw [hprodB]
  slice_lhs 3 4 => rw [Functor.map_comp]
  simp only [Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem compA_inv_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    M.map (f ×ₘ g) ≫ (compA M L R X' Y').inv =
      (compA M L R X Y).inv ≫ (f ⊗ₘ g) := by
  have hA := compA_natural M L R f g
  calc M.map (f ×ₘ g) ≫ (compA M L R X' Y').inv
      = 𝟙 _ ≫ (M.map (f ×ₘ g) ≫ (compA M L R X' Y').inv) := by
        rw [Category.id_comp]
      _ = ((compA M L R X Y).inv ≫ (compA M L R X Y).hom) ≫
        (M.map (f ×ₘ g) ≫ (compA M L R X' Y').inv) := by
        rw [Iso.inv_hom_id]
      _ = (compA M L R X Y).inv ≫ ((compA M L R X Y).hom ≫ M.map (f ×ₘ g)) ≫
        (compA M L R X' Y').inv := by
        simp only [Category.assoc]
      _ = (compA M L R X Y).inv ≫ ((f ⊗ₘ g) ≫ (compA M L R X' Y').hom) ≫
        (compA M L R X' Y').inv := by
        rw [← hA]
      _ = (compA M L R X Y).inv ≫ (f ⊗ₘ g) ≫
        ((compA M L R X' Y').hom ≫ (compA M L R X' Y').inv) := by
        simp only [Category.assoc]
      _ = (compA M L R X Y).inv ≫ (f ⊗ₘ g) := by
        simp only [Iso.hom_inv_id, Category.comp_id]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem candBeta_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (candBeta M L R X' Y').hom =
      (candBeta M L R X Y).hom ≫ (g ⊗ₘ f) := by
  have hB := compB_natural M L R f g
  have hAinv := compA_inv_natural M L R g f
  simp only [candBeta, Iso.trans_hom, Iso.symm_hom] at ⊢
  slice_lhs 1 2 => rw [hB]
  slice_lhs 2 3 => rw [hAinv]
  simp only [Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem candBeta_natural_right (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    X ◁ g ≫ (candBeta M L R X Y').hom =
      (candBeta M L R X Y).hom ≫ g ▷ X := by
  have h4 := candBeta_natural M L R (𝟙 X) g
  have hleft : (𝟙 X ⊗ₘ g) = X ◁ g := by
    simp only [tensorHom_def, id_whiskerRight, Category.id_comp]
  have hright : (g ⊗ₘ 𝟙 X) = g ▷ X := by
    simp only [tensorHom_def, whiskerLeft_id, Category.comp_id]
  rw [hleft, hright] at h4
  exact h4

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem candBeta_natural_left {X X' : C} (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ (candBeta M L R X' Y).hom =
      (candBeta M L R X Y).hom ≫ Y ◁ f := by
  have h4 := candBeta_natural M L R f (𝟙 Y)
  have hleft : (f ⊗ₘ 𝟙 Y) = f ▷ Y := by
    simp only [tensorHom_def, whiskerLeft_id, Category.comp_id]
  have hright : (𝟙 Y ⊗ₘ f) = Y ◁ f := by
    simp only [tensorHom_def, id_whiskerRight, Category.id_comp]
  rw [hleft, hright] at h4
  exact h4

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Reusable bifunctor braiding iso from a source-faithful multiplication.

The natural isomorphism alone does not encode hexagons; `ofMultiplication` below
packages the two proved hexagons. -/
noncomputable def multiplicationBraiding :
    curriedTensor C ≅ (curriedTensor C).flip :=
  NatIso.ofComponents (fun X => NatIso.ofComponents
    (fun Y =>
      ((((L.app X).symm ⊗ᵢ (R.app Y).symm) ≪≫
        Functor.Monoidal.μIso M (𝟙_ C, X) (Y, 𝟙_ C) ≪≫
        M.mapIso ((λ_ Y).prod (ρ_ X))) ≪≫
      ((((R.app Y).symm ⊗ᵢ (L.app X).symm) ≪≫
        Functor.Monoidal.μIso M (Y, 𝟙_ C) (𝟙_ C, X) ≪≫
        M.mapIso ((ρ_ Y).prod (λ_ X))).symm)))
    (fun g => by exact candBeta_natural_right M L R X g))
    (fun f => by
      ext Y
      simp only [NatTrans.comp_app, NatIso.ofComponents_hom_app]
      exact candBeta_natural_left M L R f Y)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Fully expanded six-factor hom for `multiplicationBraiding`, with no private names. -/
theorem multiplicationBraiding_hom (X Y : C) :
    ((multiplicationBraiding M L R).hom.app X).app Y =
      (((L.app X).inv ⊗ₘ (R.app Y).inv) ≫
        Functor.LaxMonoidal.μ M (𝟙_ C, X) (Y, 𝟙_ C) ≫
        M.map (((λ_ Y).hom ×ₘ (ρ_ X).hom)) ≫
        M.map (((ρ_ Y).inv ×ₘ (λ_ X).inv)) ≫
        Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (𝟙_ C, X) ≫
        ((R.app Y).hom ⊗ₘ (L.app X).hom)) := by
  simp only [multiplicationBraiding, NatIso.ofComponents_hom_app,
    Iso.trans_hom, Iso.trans_inv, tensorIso_hom, tensorIso_inv, Iso.symm_hom,
    Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Iso.prod_hom,
    Functor.Monoidal.μIso_inv, Functor.mapIso_inv, Iso.prod_inv,
    Iso.symm_inv, Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Private splitting of `R` inverse via `R_tensor`. -/
private theorem R_inv_split
    (R_tensor : ∀ X Y : C,
      Functor.LaxMonoidal.μ M (X, 𝟙_ C) (Y, 𝟙_ C) ≫
        M.map (𝟙 (X ⊗ Y) ×ₘ (ρ_ (𝟙_ C)).hom) ≫
        (R.app (X ⊗ Y)).hom =
      (R.app X).hom ⊗ₘ (R.app Y).hom)
    (Y Z : C) :
    R.inv.app (Y ⊗ Z) =
      ((RtoM M R Y).hom ⊗ₘ (RtoM M R Z).hom) ≫
        Functor.LaxMonoidal.μ M (Y, 𝟙_ C) (Z, 𝟙_ C) ≫
          M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).hom) := by
  change (R.app (Y ⊗ Z)).inv = _
  have h := R_tensor Y Z
  have hIso : ((R.app Y).inv ⊗ₘ (R.app Z).inv) ≫
      ((R.app Y).hom ⊗ₘ (R.app Z).hom) = 𝟙 ((𝟭 C).obj Y ⊗ (𝟭 C).obj Z) := by
    simp
  have ha : ((((RtoM M R Y).hom ⊗ₘ (RtoM M R Z).hom) ≫
      Functor.LaxMonoidal.μ M (Y, 𝟙_ C) (Z, 𝟙_ C) ≫
        M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).hom)) ≫
      (R.app (Y ⊗ Z)).hom) = 𝟙 (Y ⊗ Z) := by
    calc ((((RtoM M R Y).hom ⊗ₘ (RtoM M R Z).hom) ≫
          Functor.LaxMonoidal.μ M (Y, 𝟙_ C) (Z, 𝟙_ C) ≫
            M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).hom)) ≫
          (R.app (Y ⊗ Z)).hom)
        = ((RtoM M R Y).hom ⊗ₘ (RtoM M R Z).hom) ≫
            (Functor.LaxMonoidal.μ M (Y, 𝟙_ C) (Z, 𝟙_ C) ≫
              M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).hom) ≫
                (R.app (Y ⊗ Z)).hom) := by
          simp only [Category.assoc]
        _ = ((RtoM M R Y).hom ⊗ₘ (RtoM M R Z).hom) ≫
            ((R.app Y).hom ⊗ₘ (R.app Z).hom) := by
          rw [h]
        _ = 𝟙 (Y ⊗ Z) := by
          exact hIso
  calc (R.app (Y ⊗ Z)).inv
      = ((((RtoM M R Y).hom ⊗ₘ (RtoM M R Z).hom) ≫
          Functor.LaxMonoidal.μ M (Y, 𝟙_ C) (Z, 𝟙_ C) ≫
            M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).hom)) ≫
          (R.app (Y ⊗ Z)).hom) ≫ (R.app (Y ⊗ Z)).inv := by
        rw [ha]
        exact (Category.id_comp _).symm
    _ = ((RtoM M R Y).hom ⊗ₘ (RtoM M R Z).hom) ≫
          Functor.LaxMonoidal.μ M (Y, 𝟙_ C) (Z, 𝟙_ C) ≫
            M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).hom) := by
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Private splitting of `L` inverse via `L_tensor`. -/
private theorem L_inv_split
    (L_tensor : ∀ X Y : C,
      Functor.LaxMonoidal.μ M (𝟙_ C, X) (𝟙_ C, Y) ≫
        M.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y)) ≫
        (L.app (X ⊗ Y)).hom =
      (L.app X).hom ⊗ₘ (L.app Y).hom)
    (X Y : C) :
    L.inv.app (X ⊗ Y) =
      ((LtoM M L X).hom ⊗ₘ (LtoM M L Y).hom) ≫
        Functor.LaxMonoidal.μ M (𝟙_ C, X) (𝟙_ C, Y) ≫
          M.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y)) := by
  change (L.app (X ⊗ Y)).inv = _
  have h := L_tensor X Y
  have hIso : ((L.app X).inv ⊗ₘ (L.app Y).inv) ≫
      ((L.app X).hom ⊗ₘ (L.app Y).hom) = 𝟙 ((𝟭 C).obj X ⊗ (𝟭 C).obj Y) := by
    simp
  have ha : ((((LtoM M L X).hom ⊗ₘ (LtoM M L Y).hom) ≫
      Functor.LaxMonoidal.μ M (𝟙_ C, X) (𝟙_ C, Y) ≫
        M.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y))) ≫
      (L.app (X ⊗ Y)).hom) = 𝟙 (X ⊗ Y) := by
    calc ((((LtoM M L X).hom ⊗ₘ (LtoM M L Y).hom) ≫
          Functor.LaxMonoidal.μ M (𝟙_ C, X) (𝟙_ C, Y) ≫
            M.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y))) ≫
          (L.app (X ⊗ Y)).hom)
        = ((LtoM M L X).hom ⊗ₘ (LtoM M L Y).hom) ≫
            (Functor.LaxMonoidal.μ M (𝟙_ C, X) (𝟙_ C, Y) ≫
              M.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y)) ≫
                (L.app (X ⊗ Y)).hom) := by
          simp only [Category.assoc]
        _ = ((LtoM M L X).hom ⊗ₘ (LtoM M L Y).hom) ≫
            ((L.app X).hom ⊗ₘ (L.app Y).hom) := by
          rw [h]
        _ = 𝟙 (X ⊗ Y) := by
          exact hIso
  calc (L.app (X ⊗ Y)).inv
      = ((((LtoM M L X).hom ⊗ₘ (LtoM M L Y).hom) ≫
          Functor.LaxMonoidal.μ M (𝟙_ C, X) (𝟙_ C, Y) ≫
            M.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y))) ≫
          (L.app (X ⊗ Y)).hom) ≫ (L.app (X ⊗ Y)).inv := by
        rw [ha]
        exact (Category.id_comp _).symm
    _ = ((LtoM M L X).hom ⊗ₘ (LtoM M L Y).hom) ≫
          Functor.LaxMonoidal.μ M (𝟙_ C, X) (𝟙_ C, Y) ≫
            M.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y)) := by
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Private splitting of `R` hom via `R_tensor` and `δ`. -/
private theorem R_hom_split
    (R_tensor : ∀ X Y : C,
      Functor.LaxMonoidal.μ M (X, 𝟙_ C) (Y, 𝟙_ C) ≫
        M.map (𝟙 (X ⊗ Y) ×ₘ (ρ_ (𝟙_ C)).hom) ≫
        (R.app (X ⊗ Y)).hom =
      (R.app X).hom ⊗ₘ (R.app Y).hom)
    (Y Z : C) :
    R.hom.app (Y ⊗ Z) =
      M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).inv) ≫
        Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (Z, 𝟙_ C) ≫
          ((R.app Y).hom ⊗ₘ (R.app Z).hom) := by
  change (R.app (Y ⊗ Z)).hom = _
  have h := R_tensor Y Z
  have h2 : (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).inv) ≫
      (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).hom) = 𝟙 _ :=
    Iso.inv_hom_id ((Iso.refl (Y ⊗ Z)).prod (ρ_ (𝟙_ C)))
  have hb : M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).inv) ≫
      M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).hom) = 𝟙 _ := by
    rw [← Functor.map_comp, h2]
    exact Functor.map_id M _
  have hδμ : Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (Z, 𝟙_ C) ≫
      Functor.LaxMonoidal.μ M (Y, 𝟙_ C) (Z, 𝟙_ C) = 𝟙 _ :=
    Functor.Monoidal.δ_μ M _ _
  have step2 : (M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).inv) ≫
      Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (Z, 𝟙_ C) ≫
        Functor.LaxMonoidal.μ M (Y, 𝟙_ C) (Z, 𝟙_ C)) =
      M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).inv) := by
    have e1 : (M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).inv) ≫
        Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (Z, 𝟙_ C) ≫
          Functor.LaxMonoidal.μ M (Y, 𝟙_ C) (Z, 𝟙_ C)) =
        (M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).inv) ≫
          (Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (Z, 𝟙_ C) ≫
            Functor.LaxMonoidal.μ M (Y, 𝟙_ C) (Z, 𝟙_ C))) :=
      rfl
    rw [e1, hδμ]
    exact Category.comp_id _
  have hR : M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).inv) ≫
      Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (Z, 𝟙_ C) ≫
        ((R.app Y).hom ⊗ₘ (R.app Z).hom) =
      (R.app (Y ⊗ Z)).hom := by
    calc M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).inv) ≫
            Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (Z, 𝟙_ C) ≫
              ((R.app Y).hom ⊗ₘ (R.app Z).hom)
        = M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).inv) ≫
            Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (Z, 𝟙_ C) ≫
              (Functor.LaxMonoidal.μ M (Y, 𝟙_ C) (Z, 𝟙_ C) ≫
                M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).hom) ≫
                  (R.app (Y ⊗ Z)).hom) := by
          rw [← h]
        _ = (M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).inv) ≫
            Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (Z, 𝟙_ C) ≫
              Functor.LaxMonoidal.μ M (Y, 𝟙_ C) (Z, 𝟙_ C)) ≫
            M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).hom) ≫
              (R.app (Y ⊗ Z)).hom := by
          simp only [Category.assoc]
        _ = M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).inv) ≫
            M.map (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).hom) ≫
              (R.app (Y ⊗ Z)).hom := by
          rw [step2]
        _ = (R.app (Y ⊗ Z)).hom := by
          rw [← Category.assoc, hb]
          exact Category.id_comp _
  exact hR.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Private splitting of `L` hom via `L_tensor` and `δ`. -/
private theorem L_hom_split
    (L_tensor : ∀ X Y : C,
      Functor.LaxMonoidal.μ M (𝟙_ C, X) (𝟙_ C, Y) ≫
        M.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y)) ≫
        (L.app (X ⊗ Y)).hom =
      (L.app X).hom ⊗ₘ (L.app Y).hom)
    (X Y : C) :
    L.hom.app (X ⊗ Y) =
      M.map ((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (X ⊗ Y)) ≫
        Functor.OplaxMonoidal.δ M (𝟙_ C, X) (𝟙_ C, Y) ≫
          ((L.app X).hom ⊗ₘ (L.app Y).hom) := by
  change (L.app (X ⊗ Y)).hom = _
  have h := L_tensor X Y
  have h2 : ((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (X ⊗ Y)) ≫
      ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y)) = 𝟙 _ :=
    Iso.inv_hom_id ((λ_ (𝟙_ C)).prod (Iso.refl (X ⊗ Y)))
  have hb : M.map ((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (X ⊗ Y)) ≫
      M.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y)) = 𝟙 _ := by
    rw [← Functor.map_comp, h2]
    exact Functor.map_id M _
  have hδμ : Functor.OplaxMonoidal.δ M (𝟙_ C, X) (𝟙_ C, Y) ≫
      Functor.LaxMonoidal.μ M (𝟙_ C, X) (𝟙_ C, Y) = 𝟙 _ :=
    Functor.Monoidal.δ_μ M _ _
  have step2 : (M.map ((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (X ⊗ Y)) ≫
      Functor.OplaxMonoidal.δ M (𝟙_ C, X) (𝟙_ C, Y) ≫
        Functor.LaxMonoidal.μ M (𝟙_ C, X) (𝟙_ C, Y)) =
      M.map ((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (X ⊗ Y)) := by
    have e1 : (M.map ((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (X ⊗ Y)) ≫
        Functor.OplaxMonoidal.δ M (𝟙_ C, X) (𝟙_ C, Y) ≫
          Functor.LaxMonoidal.μ M (𝟙_ C, X) (𝟙_ C, Y)) =
        (M.map ((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (X ⊗ Y)) ≫
          (Functor.OplaxMonoidal.δ M (𝟙_ C, X) (𝟙_ C, Y) ≫
            Functor.LaxMonoidal.μ M (𝟙_ C, X) (𝟙_ C, Y))) :=
      rfl
    rw [e1, hδμ]
    exact Category.comp_id _
  have hL : M.map ((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (X ⊗ Y)) ≫
      Functor.OplaxMonoidal.δ M (𝟙_ C, X) (𝟙_ C, Y) ≫
        ((L.app X).hom ⊗ₘ (L.app Y).hom) =
      (L.app (X ⊗ Y)).hom := by
    calc M.map ((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (X ⊗ Y)) ≫
            Functor.OplaxMonoidal.δ M (𝟙_ C, X) (𝟙_ C, Y) ≫
              ((L.app X).hom ⊗ₘ (L.app Y).hom)
        = M.map ((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (X ⊗ Y)) ≫
            Functor.OplaxMonoidal.δ M (𝟙_ C, X) (𝟙_ C, Y) ≫
              (Functor.LaxMonoidal.μ M (𝟙_ C, X) (𝟙_ C, Y) ≫
                M.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y)) ≫
                  (L.app (X ⊗ Y)).hom) := by
          rw [← h]
        _ = (M.map ((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (X ⊗ Y)) ≫
            Functor.OplaxMonoidal.δ M (𝟙_ C, X) (𝟙_ C, Y) ≫
              Functor.LaxMonoidal.μ M (𝟙_ C, X) (𝟙_ C, Y)) ≫
            M.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y)) ≫
              (L.app (X ⊗ Y)).hom := by
          simp only [Category.assoc]
        _ = M.map ((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (X ⊗ Y)) ≫
            M.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y)) ≫
              (L.app (X ⊗ Y)).hom := by
          rw [step2]
        _ = (L.app (X ⊗ Y)).hom := by
          rw [← Category.assoc, hb]
          exact Category.id_comp _
  exact hL.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Strong-monoidal associator bridge for `M`, forwarding a source-side
`f ▷ T ≫ α.hom ≫ A ◁ g` past `μ`/`δ`. -/
private theorem map_associator_hom_bridge {A B T P Q : C × C}
    (f : P ⟶ A ⊗ B) (g : B ⊗ T ⟶ Q) :
    Functor.LaxMonoidal.μ M P T ≫
      M.map ((f ▷ T) ≫ (α_ A B T).hom ≫ A ◁ g) ≫
      Functor.OplaxMonoidal.δ M A Q =
    (M.map f ▷ M.obj T) ≫
      (Functor.OplaxMonoidal.δ M A B ▷ M.obj T) ≫
      (α_ (M.obj A) (M.obj B) (M.obj T)).hom ≫
      (M.obj A ◁ Functor.LaxMonoidal.μ M B T) ≫
      (M.obj A ◁ M.map g) := by
  have hAssoc := Functor.Monoidal.map_associator' M A B T
  have hNatUseR := Functor.OplaxMonoidal.δ_natural_right M A g
  have hRHS : (M.map f ▷ M.obj T) ≫
      (Functor.OplaxMonoidal.δ M A B ▷ M.obj T) ≫
      (α_ (M.obj A) (M.obj B) (M.obj T)).hom ≫
      (M.obj A ◁ Functor.LaxMonoidal.μ M B T) ≫
      (M.obj A ◁ M.map g) =
    Functor.LaxMonoidal.μ M P T ≫
      M.map ((f ▷ T) ≫ (α_ A B T).hom ≫ A ◁ g) ≫
      Functor.OplaxMonoidal.δ M A Q := by
    calc (M.map f ▷ M.obj T) ≫
          (Functor.OplaxMonoidal.δ M A B ▷ M.obj T) ≫
          (α_ (M.obj A) (M.obj B) (M.obj T)).hom ≫
          (M.obj A ◁ Functor.LaxMonoidal.μ M B T) ≫
          (M.obj A ◁ M.map g)
        = (M.map f ▷ M.obj T) ≫
          (Functor.OplaxMonoidal.δ M A B ▷ M.obj T) ≫
          (Functor.LaxMonoidal.μ M A B ▷ M.obj T ≫
            Functor.LaxMonoidal.μ M (A ⊗ B) T ≫
            M.map (α_ A B T).hom ≫
            Functor.OplaxMonoidal.δ M A (B ⊗ T) ≫
            M.obj A ◁ Functor.OplaxMonoidal.δ M B T) ≫
          (M.obj A ◁ Functor.LaxMonoidal.μ M B T) ≫
          (M.obj A ◁ M.map g) := by rw [hAssoc]
        _ = (M.map f ▷ M.obj T) ≫
          Functor.LaxMonoidal.μ M (A ⊗ B) T ≫
          M.map (α_ A B T).hom ≫
          Functor.OplaxMonoidal.δ M A (B ⊗ T) ≫
          (M.obj A ◁ M.map g) := by
          simp only [Category.assoc,
            Functor.Monoidal.whiskerRight_δ_μ_assoc,
            Functor.Monoidal.whiskerLeft_δ_μ_assoc]
        _ = Functor.LaxMonoidal.μ M P T ≫
          M.map (f ▷ T) ≫
          M.map (α_ A B T).hom ≫
          M.map (A ◁ g) ≫
          Functor.OplaxMonoidal.δ M A Q := by
          simp only [hNatUseR,
            Functor.LaxMonoidal.μ_natural_left_assoc]
        _ = Functor.LaxMonoidal.μ M P T ≫
          M.map ((f ▷ T) ≫ (α_ A B T).hom ≫ A ◁ g) ≫
          Functor.OplaxMonoidal.δ M A Q := by
          simp only [Functor.map_comp, Category.assoc]
  exact hRHS.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Inverse-dual associator bridge for `M`, forwarding a source-side
`A ◁ f ≫ α.inv ≫ g ▷ T` past `μ`/`δ`. -/
private theorem map_associator_inv_bridge {A B T P Q : C × C}
    (f : Q ⟶ B ⊗ T) (g : A ⊗ B ⟶ P) :
    Functor.LaxMonoidal.μ M A Q ≫
      M.map ((A ◁ f) ≫ (α_ A B T).inv ≫ (g ▷ T)) ≫
      Functor.OplaxMonoidal.δ M P T =
    (M.obj A ◁ M.map f) ≫
      (M.obj A ◁ Functor.OplaxMonoidal.δ M B T) ≫
      (α_ (M.obj A) (M.obj B) (M.obj T)).inv ≫
      (Functor.LaxMonoidal.μ M A B ▷ M.obj T) ≫
      (M.map g ▷ M.obj T) := by
  have hAssoc := Functor.Monoidal.map_associator_inv' M A B T
  have hNatUseL := Functor.OplaxMonoidal.δ_natural_left M g T
  have hRHS : (M.obj A ◁ M.map f) ≫
      (M.obj A ◁ Functor.OplaxMonoidal.δ M B T) ≫
      (α_ (M.obj A) (M.obj B) (M.obj T)).inv ≫
      (Functor.LaxMonoidal.μ M A B ▷ M.obj T) ≫
      (M.map g ▷ M.obj T) =
    Functor.LaxMonoidal.μ M A Q ≫
      M.map ((A ◁ f) ≫ (α_ A B T).inv ≫ (g ▷ T)) ≫
      Functor.OplaxMonoidal.δ M P T := by
    calc (M.obj A ◁ M.map f) ≫
          (M.obj A ◁ Functor.OplaxMonoidal.δ M B T) ≫
          (α_ (M.obj A) (M.obj B) (M.obj T)).inv ≫
          (Functor.LaxMonoidal.μ M A B ▷ M.obj T) ≫
          (M.map g ▷ M.obj T)
        = (M.obj A ◁ M.map f) ≫
          (M.obj A ◁ Functor.OplaxMonoidal.δ M B T) ≫
          (M.obj A ◁ Functor.LaxMonoidal.μ M B T ≫
            Functor.LaxMonoidal.μ M A (B ⊗ T) ≫
            M.map (α_ A B T).inv ≫
            Functor.OplaxMonoidal.δ M (A ⊗ B) T ≫
            Functor.OplaxMonoidal.δ M A B ▷ M.obj T) ≫
          (Functor.LaxMonoidal.μ M A B ▷ M.obj T) ≫
          (M.map g ▷ M.obj T) := by rw [hAssoc]
        _ = (M.obj A ◁ M.map f) ≫
          Functor.LaxMonoidal.μ M A (B ⊗ T) ≫
          M.map (α_ A B T).inv ≫
          Functor.OplaxMonoidal.δ M (A ⊗ B) T ≫
          (M.map g ▷ M.obj T) := by
          simp only [Category.assoc,
            Functor.Monoidal.whiskerRight_δ_μ_assoc,
            Functor.Monoidal.whiskerLeft_δ_μ_assoc]
        _ = Functor.LaxMonoidal.μ M A Q ≫
          M.map (A ◁ f) ≫
          M.map (α_ A B T).inv ≫
          M.map (g ▷ T) ≫
          Functor.OplaxMonoidal.δ M P T := by
          simp only [hNatUseL,
            Functor.LaxMonoidal.μ_natural_right_assoc]
        _ = Functor.LaxMonoidal.μ M A Q ≫
          M.map ((A ◁ f) ≫ (α_ A B T).inv ≫ (g ▷ T)) ≫
          Functor.OplaxMonoidal.δ M P T := by
          simp only [Functor.map_comp, Category.assoc]
  exact hRHS.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Braided category from a monoidal multiplication plus the two tensor
compatibility laws `L_tensor` and `R_tensor`. The braiding is definitionally
`multiplicationBraiding`; both hexagons are proved against `M` lax
associativity (and its inverse). -/
@[instance_reducible] noncomputable def ofMultiplication
    (L_tensor : ∀ X Y : C,
      Functor.LaxMonoidal.μ M (𝟙_ C, X) (𝟙_ C, Y) ≫
        M.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y)) ≫
        (L.app (X ⊗ Y)).hom =
      (L.app X).hom ⊗ₘ (L.app Y).hom)
    (R_tensor : ∀ X Y : C,
      Functor.LaxMonoidal.μ M (X, 𝟙_ C) (Y, 𝟙_ C) ≫
        M.map (𝟙 (X ⊗ Y) ×ₘ (ρ_ (𝟙_ C)).hom) ≫
        (R.app (X ⊗ Y)).hom =
      (R.app X).hom ⊗ₘ (R.app Y).hom) :
    BraidedCategory C where
  braiding X Y := ((multiplicationBraiding M L R).app X).app Y
  braiding_naturality_right _ _ _ _ :=
    ((multiplicationBraiding M L R).app _).hom.naturality _
  braiding_naturality_left _ _ :=
    NatTrans.congr_app ((multiplicationBraiding M L R).hom.naturality _) _
  hexagon_forward X Y Z := by
    change (α_ X Y Z).hom ≫ ((multiplicationBraiding M L R).hom.app X).app (Y ⊗ Z) ≫
        (α_ Y Z X).hom =
        ((((multiplicationBraiding M L R).hom.app X).app Y) ▷ Z) ≫ (α_ Y X Z).hom ≫
          (Y ◁ (((multiplicationBraiding M L R).hom.app X).app Z))
    simp only [multiplicationBraiding_hom]
    simp only [R_inv_split M R R_tensor Y Z, R_hom_split M R R_tensor Y Z,
      whiskerLeft_comp, comp_whiskerRight, Iso.app_hom, Iso.app_inv,
      Functor.flip_obj_obj, curriedTensor_obj_obj, Functor.id_obj, Functor.comp_obj,
      Prod.sectR_obj, Prod.sectL_obj, prodMonoidal_tensorObj, Category.assoc]
    simp only [tensorHom_def, whiskerLeft_comp, comp_whiskerRight]
    simp only [← comp_whiskerRight, ← whiskerLeft_comp, Category.assoc]
    simp only [whiskerRight_tensor, tensor_whiskerLeft]
    simp only [Iso.inv_hom_id, Category.comp_id, Category.assoc]
    simp only [whiskerLeft_comp, comp_whiskerRight]
    have cRY : R.inv.app Y = (RtoM M R Y).hom := rfl
    have cRZ : R.inv.app Z = (RtoM M R Z).hom := rfl
    have cLX : L.inv.app X = (LtoM M L X).hom := rfl
    have cRhY : R.hom.app Y = (RtoM M R Y).inv := rfl
    have cRhZ : R.hom.app Z = (RtoM M R Z).inv := rfl
    have cLhX : L.hom.app X = (LtoM M L X).inv := rfl
    simp only [← Category.assoc, ← Functor.map_comp]
    simp only [cRY, cRZ, cLX, cRhY, cRhZ, cLhX]
    simp only [Category.assoc]
    simp only [← Category.assoc]
    simp only [Iso.hom_inv_id, Category.id_comp]
    slice_lhs 2 3 => rw [← associator_naturality_middle]
    slice_rhs 9 10 => rw [← associator_naturality_middle]
    slice_lhs 3 4 => rw [← associator_naturality_right]
    slice_rhs 10 11 => rw [← associator_naturality_right]
    slice_rhs 8 9 => rw [← comp_whiskerRight, ← whiskerLeft_comp, Iso.inv_hom_id,
      whiskerLeft_id, id_whiskerRight]
    slice_rhs 7 8 => rw [Category.comp_id]
    slice_rhs 8 9 => rw [associator_naturality_right]
    slice_rhs 7 8 => rw [associator_naturality_left]
    slice_lhs 6 7 => rw [Functor.LaxMonoidal.μ_natural_right]
    slice_lhs 9 10 => rw [Functor.OplaxMonoidal.δ_natural_left]
    have hD : Functor.OplaxMonoidal.δ M (Y ⊗ Z, 𝟙_ C ⊗ 𝟙_ C) (𝟙_ C, X) ≫
        Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (Z, 𝟙_ C) ▷ M.obj (𝟙_ C, X) =
        M.map (α_ (Y, 𝟙_ C) (Z, 𝟙_ C) (𝟙_ C, X)).hom ≫
          Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (Z ⊗ 𝟙_ C, 𝟙_ C ⊗ X) ≫
            M.obj (Y, 𝟙_ C) ◁ Functor.OplaxMonoidal.δ M (Z, 𝟙_ C) (𝟙_ C, X) ≫
              (α_ (M.obj (Y, 𝟙_ C)) (M.obj (Z, 𝟙_ C)) (M.obj (𝟙_ C, X))).inv :=
      Functor.OplaxMonoidal.δ_comp_δ_whiskerRight M (Y, 𝟙_ C) (Z, 𝟙_ C) (𝟙_ C, X)
    slice_lhs 10 11 => rw [hD]
    slice_lhs 13 14 => rw [← associator_inv_naturality_left]
    slice_lhs 14 15 => rw [← associator_inv_naturality_middle]
    slice_lhs 15 16 => rw [Iso.inv_hom_id]
    slice_lhs 14 15 => rw [Category.comp_id]
    have hA : (α_ (M.obj (𝟙_ C, X)) (M.obj (Y, 𝟙_ C)) (M.obj (Z, 𝟙_ C))).hom ≫
        M.obj (𝟙_ C, X) ◁ Functor.LaxMonoidal.μ M (Y, 𝟙_ C) (Z, 𝟙_ C) ≫
          Functor.LaxMonoidal.μ M (𝟙_ C, X) (Y ⊗ Z, 𝟙_ C ⊗ 𝟙_ C) =
        Functor.LaxMonoidal.μ M (𝟙_ C, X) (Y, 𝟙_ C) ▷ M.obj (Z, 𝟙_ C) ≫
          Functor.LaxMonoidal.μ M (𝟙_ C ⊗ Y, X ⊗ 𝟙_ C) (Z, 𝟙_ C) ≫
            M.map (α_ (𝟙_ C, X) (Y, 𝟙_ C) (Z, 𝟙_ C)).hom :=
      (Functor.LaxMonoidal.associativity M (𝟙_ C, X) (Y, 𝟙_ C) (Z, 𝟙_ C)).symm
    slice_lhs 4 6 => rw [hA]
    slice_lhs 3 4 => rw [whisker_exchange]
    have hD2 : Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (Z ⊗ 𝟙_ C, 𝟙_ C ⊗ X) ≫
        M.obj (Y, 𝟙_ C) ◁ Functor.OplaxMonoidal.δ M (Z, 𝟙_ C) (𝟙_ C, X) =
        M.map (α_ (Y, 𝟙_ C) (Z, 𝟙_ C) (𝟙_ C, X)).inv ≫
          Functor.OplaxMonoidal.δ M (Y ⊗ Z, 𝟙_ C ⊗ 𝟙_ C) (𝟙_ C, X) ≫
            Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (Z, 𝟙_ C) ▷ M.obj (𝟙_ C, X) ≫
              (α_ (M.obj (Y, 𝟙_ C)) (M.obj (Z, 𝟙_ C)) (M.obj (𝟙_ C, X))).hom :=
      Functor.OplaxMonoidal.δ_comp_whiskerLeft_δ M (Y, 𝟙_ C) (Z, 𝟙_ C) (𝟙_ C, X)
    slice_lhs 11 12 => rw [hD2]
    slice_lhs 10 11 => rw [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]
    have hClean : M.map ((𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).inv) ▷ (𝟙_ C, X)) ≫
        𝟙 (M.obj (((Y, 𝟙_ C) ⊗ (Z, 𝟙_ C)) ⊗ (𝟙_ C, X))) =
        M.map ((𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).inv) ▷ (𝟙_ C, X)) :=
      Category.comp_id _
    slice_lhs 9 10 => rw [hClean]
    slice_lhs 10 11 => rw [hD]
    slice_lhs 13 14 => rw [Iso.inv_hom_id]
    slice_lhs 12 13 => rw [Category.comp_id]
    slice_lhs 7 9 => rw [← Functor.map_comp, ← Functor.map_comp]
    slice_rhs 4 5 => rw [← comp_whiskerRight, ← Functor.map_comp]
    simp only [← Functor.map_comp]
    have hRZfuse : M.map (((λ_ Y).hom ×ₘ (ρ_ X).hom) ≫ ((ρ_ Y).inv ×ₘ (λ_ X).inv)) ▷ Z ≫
        Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (𝟙_ C, X) ▷ Z =
        (M.map (((λ_ Y).hom ×ₘ (ρ_ X).hom) ≫ ((ρ_ Y).inv ×ₘ (λ_ X).inv)) ≫
          Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (𝟙_ C, X)) ▷ Z :=
      (comp_whiskerRight _ _ _).symm
    rw [hRZfuse]
    repeat rw [Category.assoc]
    slice_lhs 8 9 => rw [hD2]
    simp only [Functor.map_comp]
    slice_lhs 11 12 => rw [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]
    simp only [Category.id_comp]
    slice_lhs 10 11 => rw [← Functor.OplaxMonoidal.δ_natural_left]
    slice_lhs 13 14 => rw [← associator_naturality_left]
    slice_lhs 12 13 => rw [← comp_whiskerRight]
    slice_lhs 13 14 => rw [← associator_naturality_middle]
    have hFace1 : (α_ (𝟙_ C) Y Z).hom ≫ (λ_ (Y ⊗ Z)).hom = (λ_ Y).hom ▷ Z := by
      monoidal
    have hFace2 : (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ X ◁ (ρ_ (𝟙_ C)).hom = (ρ_ X).hom ▷ (𝟙_ C) := by
      monoidal
    have hBig : (α_ (𝟙_ C, X) (Y, 𝟙_ C) (Z, 𝟙_ C)).hom ≫
          (𝟙_ C, X) ◁ (𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).hom) ≫
          ((λ_ (Y ⊗ Z)).hom ×ₘ (ρ_ X).hom) ≫ ((ρ_ (Y ⊗ Z)).inv ×ₘ (λ_ X).inv) =
        ((λ_ Y).hom ▷ Z ≫ (ρ_ (Y ⊗ Z)).inv) ×ₘ
          (((ρ_ X).hom ▷ (𝟙_ C)) ≫ (ρ_ X).hom ≫ (λ_ X).inv) := by
      ext
      · simp
      · simp
    slice_lhs 6 9 => rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    rw [hBig]
    slice_lhs 7 8 => rw [Functor.OplaxMonoidal.δ_natural_left M _ _]
    simp only [← Category.assoc, ← Functor.map_comp]
    simp only [comp_whiskerRight, ← Category.assoc]
    slice_lhs 7 8 => rw [hD]
    simp only [← Category.assoc, ← Functor.map_comp]
    slice_lhs 7 8 => rw [hD2]
    simp only [← Category.assoc, ← Functor.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    slice_lhs 10 11 => rw [associator_naturality_middle Y _ _]
    slice_lhs 9 10 => rw [associator_naturality_left _ _ _]
    simp only [← whiskerLeft_comp, Category.assoc]
    simp only [← tensorHom_def]
    rw [cancel_epi, cancel_epi, cancel_epi]
    slice_rhs 4 9 =>
      rw [tensorHom_def']
      simp only [whiskerLeft_comp]
    simp only [Category.assoc]
    slice_rhs 3 4 => rw [← associator_naturality_right]
    slice_rhs 2 3 => rw [← whisker_exchange]
    slice_rhs 1 2 => rw [← whisker_exchange]
    simp only [Category.assoc]
    have hProd : ((𝟙_ C, X) ⊗ (Y, 𝟙_ C)) = (𝟙_ C ⊗ Y, X ⊗ 𝟙_ C) := rfl
    have hObj : M.obj ((𝟙_ C, X) ⊗ (Y, 𝟙_ C)) = M.obj (𝟙_ C ⊗ Y, X ⊗ 𝟙_ C) :=
      congrArg M.obj hProd
    have hFront : M.obj ((𝟙_ C, X) ⊗ (Y, 𝟙_ C)) ◁ (RtoM M R Z).hom =
        M.obj (𝟙_ C ⊗ Y, X ⊗ 𝟙_ C) ◁ (RtoM M R Z).hom := rfl
    simp only [hFront]
    rw [cancel_epi]
    slice_lhs 3 4 => rw [hD]
    simp only [Category.assoc]
    slice_lhs 6 7 => rw [Iso.inv_hom_id]
    simp only [Category.id_comp]
    simp only [Functor.map_comp]
    have hTail : ((RtoM M R Y).inv ⊗ₘ (RtoM M R Z).inv ⊗ₘ (LtoM M L X).inv) =
        (M.obj (Y, 𝟙_ C) ◁ ((RtoM M R Z).inv ⊗ₘ (LtoM M L X).inv)) ≫
          ((RtoM M R Y).inv ▷ (Z ⊗ X)) := by
      rw [tensorHom_def']
    rw [hTail]
    simp only [← Category.assoc]
    rw [cancel_mono]
    rw [cancel_mono]
    rw [cancel_mono]
    simp only [Category.assoc]
    have hKL : (M.obj (Y, 𝟙_ C) ◁ M.map ((λ_ Z).hom ×ₘ (ρ_ X).hom)) ≫
        (M.obj (Y, 𝟙_ C) ◁ M.map ((ρ_ Z).inv ×ₘ (λ_ X).inv)) =
        M.obj (Y, 𝟙_ C) ◁ M.map (((λ_ Z).hom ×ₘ (ρ_ X).hom) ≫
          ((ρ_ Z).inv ×ₘ (λ_ X).inv)) := by
      rw [← whiskerLeft_comp, ← Functor.map_comp]
    rw [hKL]
    simp only [← Functor.map_comp]
    -- Strong-monoidal bridge closure: fuse LHS maps, rewrite source coherence,
    -- then apply the hom associator bridge.
    -- Here a := (𝟙_ C, X), b := (Y, 𝟙_ C), c := (Z, 𝟙_ C),
    -- kXY : a ⊗ b ⟶ b ⊗ a and kXZ : a ⊗ c ⟶ c ⊗ a are the existing
    -- two-unitor composites ((λ ×ₘ ρ) ≫ (ρ.inv ×ₘ λ.inv)).
    have hSrc : (((λ_ Y).hom ▷ Z ≫ (ρ_ (Y ⊗ Z)).inv) ×ₘ
        ((ρ_ X).hom ▷ 𝟙_ C ≫ (ρ_ X).hom ≫ (λ_ X).inv)) ≫
        (((𝟙 (Y ⊗ Z) ×ₘ (ρ_ (𝟙_ C)).inv) ▷ (𝟙_ C, X))) ≫
        (α_ (Y, 𝟙_ C) (Z, 𝟙_ C) (𝟙_ C, X)).hom =
      (((((λ_ Y).hom ×ₘ (ρ_ X).hom) ≫ ((ρ_ Y).inv ×ₘ (λ_ X).inv)) ▷ (Z, 𝟙_ C))) ≫
        (α_ (Y, 𝟙_ C) (𝟙_ C, X) (Z, 𝟙_ C)).hom ≫
        (Y, 𝟙_ C) ◁ (((λ_ Z).hom ×ₘ (ρ_ X).hom) ≫ ((ρ_ Z).inv ×ₘ (λ_ X).inv)) := by
      ext <;> simp only [prodMonoidal_tensorObj, leftUnitor_whiskerRight,
        Category.assoc, whiskerRight_id, Iso.hom_inv_id, Category.comp_id,
        prodMonoidal_whiskerRight, Category.id_comp, prodMonoidal_associator,
        Iso.prod_hom, prod_comp, triangle_assoc_comp_right_inv, id_whiskerLeft,
        Iso.hom_inv_id_assoc, comp_whiskerRight, prodMonoidal_whiskerLeft,
        whiskerLeft_comp, whiskerLeft_rightUnitor_inv, whiskerLeft_rightUnitor,
        triangle_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]
    simp only [← Category.assoc, ← Functor.map_comp]
    simp only [Category.assoc]
    rw [hSrc]
    exact map_associator_hom_bridge M
      ((((λ_ Y).hom ×ₘ (ρ_ X).hom) ≫ ((ρ_ Y).inv ×ₘ (λ_ X).inv)) :
        ((𝟙_ C, X) ⊗ (Y, 𝟙_ C)) ⟶ ((Y, 𝟙_ C) ⊗ (𝟙_ C, X)))
      ((((λ_ Z).hom ×ₘ (ρ_ X).hom) ≫ ((ρ_ Z).inv ×ₘ (λ_ X).inv)) :
        ((𝟙_ C, X) ⊗ (Z, 𝟙_ C)) ⟶ ((Z, 𝟙_ C) ⊗ (𝟙_ C, X)))
  hexagon_reverse X Y Z := by
    change (α_ X Y Z).inv ≫ ((multiplicationBraiding M L R).hom.app (X ⊗ Y)).app Z ≫
        (α_ Z X Y).inv =
        (X ◁ (((multiplicationBraiding M L R).hom.app Y).app Z)) ≫ (α_ X Z Y).inv ≫
          (((((multiplicationBraiding M L R).hom.app X).app Z)) ▷ Y)
    simp only [multiplicationBraiding_hom]
    simp only [L_inv_split M L L_tensor X Y, L_hom_split M L L_tensor X Y,
      whiskerLeft_comp, comp_whiskerRight, Iso.app_hom, Iso.app_inv,
      Functor.flip_obj_obj, curriedTensor_obj_obj, Functor.id_obj, Functor.comp_obj,
      Prod.sectR_obj, Prod.sectL_obj, prodMonoidal_tensorObj, Category.assoc]
    simp only [tensorHom_def, whiskerLeft_comp, comp_whiskerRight]
    simp only [← comp_whiskerRight, ← whiskerLeft_comp, Category.assoc]
    have cRZ : R.inv.app Z = (RtoM M R Z).hom := rfl
    have cLX : L.inv.app X = (LtoM M L X).hom := rfl
    have cLY : L.inv.app Y = (LtoM M L Y).hom := rfl
    have cRhZ : R.hom.app Z = (RtoM M R Z).inv := rfl
    have cLhX : L.hom.app X = (LtoM M L X).inv := rfl
    have cLhY : L.hom.app Y = (LtoM M L Y).inv := rfl
    simp only [← Category.assoc, ← Functor.map_comp]
    simp only [cRZ, cLX, cLY, cRhZ, cLhX, cLhY]
    simp only [Category.assoc]
    simp only [whiskerLeft_comp, comp_whiskerRight, Functor.map_comp]
    slice_rhs 9 10 => rw [← associator_inv_naturality_left]
    simp only [Category.assoc]
    slice_lhs 1 2 => rw [← associator_inv_naturality_left]
    slice_rhs 1 8 => simp only [← whiskerLeft_comp]
    conv => rhs; rw [whisker_exchange (LtoM M L X).hom _]
    simp only [Category.assoc]
    rw [cancel_epi ((LtoM M L X).hom ▷ (Y ⊗ Z))]
    simp only [whiskerLeft_comp]
    slice_lhs 1 2 => rw [← associator_inv_naturality_middle]
    simp only [Category.assoc]
    rw [cancel_epi]
    slice_lhs 2 3 => rw [← comp_whiskerRight]
    -- Reverse source-coherence: move RtoM Z before composite, align inv associator.
    conv => lhs; rw [← whisker_exchange _ (RtoM M R Z).hom]
    slice_lhs 1 2 => rw [← associator_inv_naturality_right]
    simp only [Category.assoc]
    rw [cancel_epi]
    simp only [← Category.assoc, ← Functor.map_comp]
    simp only [Category.assoc]
    slice_rhs 2 3 => rw [← whiskerLeft_comp, ← Functor.map_comp]
    slice_rhs 9 10 => rw [← comp_whiskerRight, ← Functor.map_comp]
    simp only [Category.assoc]
    -- Step 1: fuse `M.map s ▷ M.obj c ≫ μ d c` by lax `μ_natural_left`.
    slice_lhs 2 2 => rw [comp_whiskerRight]
    slice_lhs 3 4 => rw [Functor.LaxMonoidal.μ_natural_left]
    -- Step 2: leading triple by inverse associativity, carry common prefix.
    have hAssocU := Functor.LaxMonoidal.associativity_inv M (𝟙_ C, X) (𝟙_ C, Y) (Z, 𝟙_ C)
    have hAssocU2 : (M.obj (𝟙_ C, X) ◁ Functor.LaxMonoidal.μ M (𝟙_ C, Y) (Z, 𝟙_ C) ≫
        Functor.LaxMonoidal.μ M (𝟙_ C, X) ((𝟙_ C, Y) ⊗ (Z, 𝟙_ C)) ≫
          M.map (α_ (𝟙_ C, X) (𝟙_ C, Y) (Z, 𝟙_ C)).inv) =
        ((α_ (M.obj (𝟙_ C, X)) (M.obj (𝟙_ C, Y)) (M.obj (Z, 𝟙_ C))).inv ≫
          Functor.LaxMonoidal.μ M (𝟙_ C, X) (𝟙_ C, Y) ▷ M.obj (Z, 𝟙_ C) ≫
            Functor.LaxMonoidal.μ M (𝟙_ C ⊗ 𝟙_ C, X ⊗ Y) (Z, 𝟙_ C)) := hAssocU
    slice_lhs 1 3 => rw [← hAssocU2]
    -- Step 3: left tail into inverse-bridge LHS plus four common suffix factors.
    slice_lhs 7 8 => rw [← whisker_exchange]
    slice_lhs 6 7 => rw [Functor.OplaxMonoidal.δ_natural_right]
    slice_lhs 8 9 => rw [← whisker_exchange]
    slice_lhs 9 10 => rw [← whisker_exchange]
    slice_lhs 10 11 => rw [← whisker_exchange]
    slice_lhs 11 12 => rw [associator_inv_naturality_left]
    slice_lhs 10 11 => rw [associator_inv_naturality_right]
    slice_lhs 9 10 => rw [associator_inv_naturality_middle]
    have hOplaxU := Functor.OplaxMonoidal.associativity_inv M (Z, 𝟙_ C) (𝟙_ C, X) (𝟙_ C, Y)
    have hOplaxU2 : (Functor.OplaxMonoidal.δ M (Z, 𝟙_ C) (𝟙_ C ⊗ 𝟙_ C, X ⊗ Y) ≫
        M.obj (Z, 𝟙_ C) ◁ Functor.OplaxMonoidal.δ M (𝟙_ C, X) (𝟙_ C, Y) ≫
          (α_ (M.obj (Z, 𝟙_ C)) (M.obj (𝟙_ C, X)) (M.obj (𝟙_ C, Y))).inv) =
        (M.map (α_ (Z, 𝟙_ C) (𝟙_ C, X) (𝟙_ C, Y)).inv ≫
          Functor.OplaxMonoidal.δ M ((Z, 𝟙_ C) ⊗ (𝟙_ C, X)) (𝟙_ C, Y) ≫
            Functor.OplaxMonoidal.δ M (Z, 𝟙_ C) (𝟙_ C, X) ▷ M.obj (𝟙_ C, Y)) := hOplaxU
    slice_lhs 7 9 => rw [hOplaxU2]
    -- Step 4: right tail normalization, RtoM cancellation, LtoM moves.
    slice_rhs 5 6 => rw [associator_inv_naturality_right]
    slice_rhs 4 5 => rw [associator_inv_naturality_middle]
    slice_rhs 6 7 => rw [whisker_exchange]
    slice_rhs 7 8 => rw [whisker_exchange]
    simp only [Category.assoc]
    slice_rhs 6 7 => rw [← comp_whiskerRight]
    slice_rhs 7 8 => rw [whisker_exchange]
    slice_rhs 8 9 => rw [whisker_exchange]
    simp only [Category.assoc, comp_whiskerRight]
    -- Step 5: fuse left maps and apply the exact source identity.
    simp only [← Category.assoc, ← Functor.map_comp]
    simp only [Category.assoc]
    -- RHS RtoM pair cancellation.
    slice_rhs 5 6 => rw [← comp_whiskerRight, ← whiskerLeft_comp, Iso.inv_hom_id,
      whiskerLeft_id, id_whiskerRight]
    slice_rhs 5 6 => rw [Category.id_comp]
    -- LHS tail LtoM migration to match the RHS tail.
    slice_lhs 6 7 => rw [← whisker_exchange]
    slice_lhs 7 8 => rw [← comp_whiskerRight]
    slice_lhs 7 7 => rw [whisker_exchange]
    -- Fuse the RHS tail to the same single-whiskered composite.
    slice_rhs 9 10 => rw [← comp_whiskerRight]
    have hSrc : (α_ (𝟙_ C, X) (𝟙_ C, Y) (Z, 𝟙_ C)).inv ≫
          (((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y)) ▷ (Z, 𝟙_ C)) ≫
          ((λ_ Z).hom ×ₘ (ρ_ (X ⊗ Y)).hom) ≫
          ((ρ_ Z).inv ×ₘ (λ_ (X ⊗ Y)).inv) ≫
          ((Z, 𝟙_ C) ◁ ((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (X ⊗ Y))) ≫
          (α_ (Z, 𝟙_ C) (𝟙_ C, X) (𝟙_ C, Y)).inv =
        ((𝟙_ C, X) ◁ ((((λ_ Z).hom ×ₘ (ρ_ Y).hom) ≫ ((ρ_ Z).inv ×ₘ (λ_ Y).inv)))) ≫
          (α_ (𝟙_ C, X) (Z, 𝟙_ C) (𝟙_ C, Y)).inv ≫
          (((((λ_ Z).hom ×ₘ (ρ_ X).hom) ≫ ((ρ_ Z).inv ×ₘ (λ_ X).inv))) ▷ (𝟙_ C, Y)) := by
      ext <;> simp only [prodMonoidal_tensorObj, prodMonoidal_associator,
        Iso.prod_inv, prodMonoidal_whiskerRight, leftUnitor_whiskerRight,
        whiskerRight_id, Category.id_comp, Iso.hom_inv_id, prodMonoidal_whiskerLeft,
        whiskerLeft_id, prod_comp, triangle_assoc_comp_left_inv,
        Iso.hom_inv_id_assoc, Category.assoc, Iso.inv_hom_id_assoc,
        whiskerLeft_comp, id_whiskerLeft, Category.comp_id,
        whiskerLeft_rightUnitor_inv, whiskerLeft_rightUnitor, comp_whiskerRight,
        leftUnitor_inv_whiskerRight, triangle_assoc_comp_right_assoc,
        whiskerLeft_inv_hom_assoc]
    rw [hSrc]
    -- Step 6: rewrite the inverse associator bridge on LHS factors 2-5, then close.
    have hBridge := map_associator_inv_bridge (A := (𝟙_ C, X)) (B := (Z, 𝟙_ C)) (T := (𝟙_ C, Y))
      (P := (Z, 𝟙_ C) ⊗ (𝟙_ C, X)) (Q := (𝟙_ C, Y) ⊗ (Z, 𝟙_ C)) M
      ((((λ_ Z).hom ×ₘ (ρ_ Y).hom) ≫ ((ρ_ Z).inv ×ₘ (λ_ Y).inv)))
      ((((λ_ Z).hom ×ₘ (ρ_ X).hom) ≫ ((ρ_ Z).inv ×ₘ (λ_ X).inv)))
    slice_lhs 2 5 => rw [hBridge]
    simp only [Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Six-factor hom for the braiding of `ofMultiplication`, with no private names. -/
theorem ofMultiplication_braiding_hom
    (L_tensor : ∀ X Y : C,
      Functor.LaxMonoidal.μ M (𝟙_ C, X) (𝟙_ C, Y) ≫
        M.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y)) ≫
        (L.app (X ⊗ Y)).hom =
      (L.app X).hom ⊗ₘ (L.app Y).hom)
    (R_tensor : ∀ X Y : C,
      Functor.LaxMonoidal.μ M (X, 𝟙_ C) (Y, 𝟙_ C) ≫
        M.map (𝟙 (X ⊗ Y) ×ₘ (ρ_ (𝟙_ C)).hom) ≫
        (R.app (X ⊗ Y)).hom =
      (R.app X).hom ⊗ₘ (R.app Y).hom)
    (X Y : C) :
    ((ofMultiplication M L R L_tensor R_tensor).braiding X Y).hom =
      (((L.app X).inv ⊗ₘ (R.app Y).inv) ≫
        Functor.LaxMonoidal.μ M (𝟙_ C, X) (Y, 𝟙_ C) ≫
        M.map (((λ_ Y).hom ×ₘ (ρ_ X).hom)) ≫
        M.map (((ρ_ Y).inv ×ₘ (λ_ X).inv)) ≫
        Functor.OplaxMonoidal.δ M (Y, 𝟙_ C) (𝟙_ C, X) ≫
        ((R.app Y).hom ⊗ₘ (L.app X).hom)) := by
  change (((multiplicationBraiding M L R).app X).app Y).hom = _
  exact multiplicationBraiding_hom M L R X Y

end BraidedCategory
end CategoryTheory

end
