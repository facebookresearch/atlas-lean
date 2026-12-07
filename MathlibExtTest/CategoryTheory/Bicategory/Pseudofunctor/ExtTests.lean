/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext
/-!
# Pseudofunctor extensionality regression tests

Extracted from production `Pseudofunctor.Ext`. Guards that `comp_assoc`,
`id_comp'`, `comp_id'` elaborate even when the goal mentions a composite
pseudofunctor, the situation where ambient simp sets can go dead after refactors
of `instances`-transparency.
-/

namespace CategoryTheory.Pseudofunctor.ExtTests

open CategoryTheory
open Bicategory

universe wA wB wC wD vA vB vC vD uA uB uC uD

variable {A : Type uA} [Bicategory.{wA, vA} A] {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C] {E : Type uD} [Bicategory.{wD, vD} E]
variable (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (H : C ⥤ᵖ E)

-- The point of these examples is not the statement, but that the goal mentions
-- a composite pseudofunctor, which is the situation in which the ambient simp set
-- can go dead. If a future refactor breaks the `instances`-transparency
-- workaround, these are what notice.

example : (F.comp G).comp H = F.comp (G.comp H) := comp_assoc F G H

example : (Pseudofunctor.id A).comp ((Pseudofunctor.id A).comp F) = F := by
  rw [id_comp', id_comp']

example (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (H : C ⥤ᵖ E) :
    (F.comp G).comp H = F.comp (G.comp H) ∧
    (Pseudofunctor.id A).comp F = F ∧
    F.comp (Pseudofunctor.id B) = F :=
  ⟨comp_assoc F G H, id_comp' F, comp_id' F⟩

end CategoryTheory.Pseudofunctor.ExtTests
