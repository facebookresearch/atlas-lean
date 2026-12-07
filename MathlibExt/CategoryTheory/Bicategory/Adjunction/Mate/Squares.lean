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
import MathlibExt.CategoryTheory.Bicategory.Interchange.Normalized

/-!
# Unit and counit squares from invertible mates

For arbitrary adjunctions, an invertible right square whose inverse is the
native mate of a left square satisfies the corresponding unit and counit
squares. All three bicategory universe levels remain independent.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

open CategoryTheory Bicategory

universe w v u

/--
The two converse-square proofs below are mechanically adapted from the private
`unitSquare_of_mateEquiv_eq_inv` and `counitSquare_of_mateEquiv_eq_inv` in
`MathlibExt.CategoryTheory.Tricategory.Morphism.Equivalence.
DoublyDegenerateIdentityEndComparison.BraidedCore`. They need only an arbitrary
bicategory and actual adjunctions; the doubly-degenerate comparison is not imported.
-/
theorem unitSquare_of_mateEquiv_eq_inv
    {D : Type u} [Bicategory.{w, v} D]
    {c d e f : D} {g : c ⟶ e} {h : d ⟶ f}
    {l₁ : c ⟶ d} {r₁ : d ⟶ c}
    {l₂ : e ⟶ f} {r₂ : f ⟶ e}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (M : g ≫ l₂ ⟶ l₁ ≫ h)
    (N : h ≫ r₂ ≅ r₁ ≫ g)
    (hmate : Bicategory.mateEquiv adj₁ adj₂ M = N.inv) :
    g ◁ adj₂.unit ≫ (Bicategory.associator _ _ _).inv ≫
        M ▷ r₂ ≫ (Bicategory.associator _ _ _).hom ≫
        l₁ ◁ N.hom ≫ (Bicategory.associator _ _ _).inv =
      (Bicategory.rightUnitor g).hom ≫
        (Bicategory.leftUnitor g).inv ≫ adj₁.unit ▷ g := by
  have hm :=
    (Bicategory.mateEquiv_eq_iff adj₁ adj₂ M N.inv).mp hmate
  simp only [Bicategory.Adjunction.homEquiv₁_symm_apply,
    Bicategory.Adjunction.homEquiv₂_apply] at hm
  have hc := congrArg
    (fun z => (Bicategory.rightUnitor g).hom ≫
      (z ≫ ((l₁ ◁ N.hom) ≫
        (Bicategory.associator l₁ r₁ g).inv))) hm
  simpa only [Category.assoc,
    ← Bicategory.whiskerLeft_comp_assoc,
    N.inv_hom_id,
    Bicategory.whiskerLeft_id,
    Category.id_comp,
    Iso.hom_inv_id_assoc,
    Iso.hom_inv_id,
    Category.comp_id] using hc.symm

/-- The counit-side equation for an invertible square whose inverse is the native mate. -/
theorem counitSquare_of_mateEquiv_eq_inv
    {D : Type u} [Bicategory.{w, v} D]
    {c d e f : D} {g : c ⟶ e} {h : d ⟶ f}
    {l₁ : c ⟶ d} {r₁ : d ⟶ c}
    {l₂ : e ⟶ f} {r₂ : f ⟶ e}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (M : g ≫ l₂ ⟶ l₁ ≫ h)
    (N : h ≫ r₂ ≅ r₁ ≫ g)
    (hmate : Bicategory.mateEquiv adj₁ adj₂ M = N.inv) :
    (Bicategory.associator h r₂ l₂).hom ≫
        Bicategory.whiskerLeft h adj₂.counit ≫
        (Bicategory.rightUnitor h).hom =
      Bicategory.whiskerRight N.hom l₂ ≫
        (Bicategory.associator r₁ g l₂).hom ≫
        Bicategory.whiskerLeft r₁ M ≫
        (Bicategory.associator r₁ l₁ h).inv ≫
        Bicategory.whiskerRight adj₁.counit h ≫
        (Bicategory.leftUnitor h).hom := by
  rw [← cancel_epi (Bicategory.whiskerRight N.inv l₂)]
  simp only [← Bicategory.comp_whiskerRight_assoc,
    N.inv_hom_id, Bicategory.id_whiskerRight,
    Category.id_comp]
  rw [← hmate, Bicategory.mateEquiv_apply']
  calc
    _ = 𝟙 ((r₁ ≫ g) ≫ l₂) ⊗≫
          ((r₁ ≫ g) ◁
            Bicategory.leftZigzag adj₂.unit adj₂.counit) ⊗≫
          (r₁ ◁ M) ⊗≫
          (adj₁.counit ▷ h) ⊗≫ 𝟙 h := by
      rw [Bicategory.leftZigzag]
      interchange_normalized
    _ = _ := by
      rw [adj₂.left_triangle]
      bicategory

end CategoryTheory.Bicategory
