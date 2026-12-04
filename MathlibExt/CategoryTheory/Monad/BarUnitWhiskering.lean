/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.MonoidalBar

/-!
# The tensor-monad unit under right tensoring

Associator naturality and the triangle identity move the original right
unitor and monoid unit to the tensor-monad unit on the last coefficient.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

universe u v

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace CategoryTheory.Monad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Right tensoring an insertion of the original monoid unit gives the
tensor-monad unit after the original associator. -/
theorem tensorMonad_eta_whiskerRight (M : C) [MonObj M] (P X : C) :
    (((ρ_ P).inv ≫ P ◁ η[M]) ▷ X) ≫ (α_ P M X).hom =
      P ◁ (tensorMonad M).η.app X := by
  change (((ρ_ P).inv ≫ P ◁ η[M]) ▷ X) ≫ (α_ P M X).hom =
    P ◁ ((λ_ X).inv ≫ (η[M] ▷ X))
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle,
    ← Category.assoc, triangle_assoc_comp_right_inv, whiskerLeft_comp]

end CategoryTheory.Monad
