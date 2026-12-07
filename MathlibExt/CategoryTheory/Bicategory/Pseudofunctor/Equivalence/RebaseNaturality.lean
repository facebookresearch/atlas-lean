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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport

/-!
# Inverse naturality under endpoint rebase

Rebasing preserves the chosen inverse transformation's complete naturality
square. The comparison follows by eliminating the two endpoint equalities.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
  {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- Endpoint rebase retains the original selected inverse naturality square. -/
theorem rebase_inv_naturality {P₀ P₁ Q₀ Q₁ : A ⥤ᵖ D}
    (hp : P₀ = P₁) (hq : Q₀ = Q₁) (E : Bicategory.Equivalence P₁ Q₁)
    {x y : A} (f : x ⟶ y) :
    HEq ((Bicategory.Equivalence.rebase hp hq E).inv.naturality f)
      (E.inv.naturality f) := by
  subst hp
  subst hq
  rfl

end CategoryTheory.Pseudofunctor
