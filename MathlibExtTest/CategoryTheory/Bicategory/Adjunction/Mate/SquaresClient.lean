/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

import MathlibExt.CategoryTheory.Bicategory.Adjunction.Mate.Squares

/-!
# Ordinary clients of the unit and counit squares of an invertible mate

The clients below use the exported module through a plain import and cover both
of its public declarations.

For two arbitrary adjunctions in one bicategory, a left square `M` and an
invertible right square `N` whose inverse is the native mate of `M`, the module
proves the unit square and the counit square. The clients apply both theorems at
arbitrary data and use them together from one hypothesis, with the three
bicategory universe levels left independent.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Bicategory

namespace MathlibExtTest.MateSquaresClient

variable {D : Type u} [Bicategory.{w, v} D]
  {c d e f : D} {g : c ⟶ e} {h : d ⟶ f}
  {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f} {r₂ : f ⟶ e}

example (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (M : g ≫ l₂ ⟶ l₁ ≫ h) (N : h ≫ r₂ ≅ r₁ ≫ g)
    (hmate : Bicategory.mateEquiv adj₁ adj₂ M = N.inv) :
    g ◁ adj₂.unit ≫ (Bicategory.associator _ _ _).inv ≫
        M ▷ r₂ ≫ (Bicategory.associator _ _ _).hom ≫
        l₁ ◁ N.hom ≫ (Bicategory.associator _ _ _).inv =
      (Bicategory.rightUnitor g).hom ≫
        (Bicategory.leftUnitor g).inv ≫ adj₁.unit ▷ g :=
  Bicategory.unitSquare_of_mateEquiv_eq_inv adj₁ adj₂ M N hmate

example (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (M : g ≫ l₂ ⟶ l₁ ≫ h) (N : h ≫ r₂ ≅ r₁ ≫ g)
    (hmate : Bicategory.mateEquiv adj₁ adj₂ M = N.inv) :
    (Bicategory.associator h r₂ l₂).hom ≫
        Bicategory.whiskerLeft h adj₂.counit ≫
        (Bicategory.rightUnitor h).hom =
      Bicategory.whiskerRight N.hom l₂ ≫
        (Bicategory.associator r₁ g l₂).hom ≫
        Bicategory.whiskerLeft r₁ M ≫
        (Bicategory.associator r₁ l₁ h).inv ≫
        Bicategory.whiskerRight adj₁.counit h ≫
        (Bicategory.leftUnitor h).hom :=
  Bicategory.counitSquare_of_mateEquiv_eq_inv adj₁ adj₂ M N hmate

example (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (M : g ≫ l₂ ⟶ l₁ ≫ h) (N : h ≫ r₂ ≅ r₁ ≫ g)
    (hmate : Bicategory.mateEquiv adj₁ adj₂ M = N.inv) :
    (g ◁ adj₂.unit ≫ (Bicategory.associator _ _ _).inv ≫
        M ▷ r₂ ≫ (Bicategory.associator _ _ _).hom ≫
        l₁ ◁ N.hom ≫ (Bicategory.associator _ _ _).inv =
      (Bicategory.rightUnitor g).hom ≫
        (Bicategory.leftUnitor g).inv ≫ adj₁.unit ▷ g) ∧
    ((Bicategory.associator h r₂ l₂).hom ≫
        Bicategory.whiskerLeft h adj₂.counit ≫
        (Bicategory.rightUnitor h).hom =
      Bicategory.whiskerRight N.hom l₂ ≫
        (Bicategory.associator r₁ g l₂).hom ≫
        Bicategory.whiskerLeft r₁ M ≫
        (Bicategory.associator r₁ l₁ h).inv ≫
        Bicategory.whiskerRight adj₁.counit h ≫
        (Bicategory.leftUnitor h).hom) :=
  ⟨Bicategory.unitSquare_of_mateEquiv_eq_inv adj₁ adj₂ M N hmate,
    Bicategory.counitSquare_of_mateEquiv_eq_inv adj₁ adj₂ M N hmate⟩

#print axioms CategoryTheory.Bicategory.unitSquare_of_mateEquiv_eq_inv
#print axioms CategoryTheory.Bicategory.counitSquare_of_mateEquiv_eq_inv

end MathlibExtTest.MateSquaresClient

end
