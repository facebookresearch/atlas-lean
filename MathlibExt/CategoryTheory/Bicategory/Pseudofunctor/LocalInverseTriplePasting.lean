/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.LocalInverseCounitPasting

@[expose] public section

/-!
# Whole local-counit triple comparisons

The three actual local counits are composed using ordinary native
whiskering. Original associator naturality compares the full left and
right triple paths, retaining every factor and both inverse triangles.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B}
  {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}

/-- The SAME three counits compare the complete right-associated words. -/
def localCounitTripleRight (κf : f' ≅ f) (κg : g' ≅ g) (κh : h' ≅ h) :
    f' ≫ (g' ≫ h') ≅ f ≫ (g ≫ h) :=
  Bicategory.whiskerRightIso κf (g' ≫ h') ≪≫
    Bicategory.whiskerLeftIso f (Bicategory.whiskerRightIso κg h' ≪≫ Bicategory.whiskerLeftIso g κh)

/-- The SAME three counits compare the complete left-associated words. -/
def localCounitTripleLeft (κf : f' ≅ f) (κg : g' ≅ g) (κh : h' ≅ h) :
    (f' ≫ g') ≫ h' ≅ (f ≫ g) ≫ h :=
  Bicategory.whiskerRightIso
    (Bicategory.whiskerRightIso κf g' ≪≫ Bicategory.whiskerLeftIso f κg) h' ≪≫
    Bicategory.whiskerLeftIso (f ≫ g) κh

/-- Original associator naturality retains the SAME whole local-counit triple pasting. -/
theorem localCounitTriple_associator (κf : f' ≅ f) (κg : g' ≅ g) (κh : h' ≅ h) :
    (α_ f' g' h').hom ≫ (localCounitTripleRight κf κg κh).hom =
      (localCounitTripleLeft κf κg κh).hom ≫ (α_ f g h).hom := by
  dsimp only [localCounitTripleRight, localCounitTripleLeft, Iso.trans_hom,
    Bicategory.whiskerRightIso, Bicategory.whiskerLeftIso]
  simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc]
  rw [← Bicategory.associator_naturality_left_assoc, ← Bicategory.associator_naturality_middle_assoc,
    ← Bicategory.associator_naturality_right]

end CategoryTheory.Bicategory
