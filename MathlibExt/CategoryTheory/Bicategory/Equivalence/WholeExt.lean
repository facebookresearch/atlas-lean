/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Basic

/-! Heterogeneous equality of whole chosen adjoint equivalences from all their data. -/

@[expose] public section

namespace CategoryTheory.Bicategory.Equivalence

universe w v u

/-- Equal endpoints, entire hom/inverse and both adjoint cap maps identify the whole equivalence. -/
theorem heq_of_hom_fields {C : Type u} [Bicategory.{w, v} C]
    {a₀ a₁ b₀ b₁ : C} (ha : a₀ = a₁) (hb : b₀ = b₁)
    (E₀ : Equivalence a₀ b₀) (E₁ : Equivalence a₁ b₁)
    (hHom : HEq E₀.hom E₁.hom) (hInv : HEq E₀.inv E₁.inv)
    (hUnit : HEq E₀.unit.hom E₁.unit.hom)
    (hCounit : HEq E₀.counit.hom E₁.counit.hom) : HEq E₀ E₁ := by
  subst ha
  subst hb
  rcases E₀ with ⟨hom₀, inv₀, unit₀, counit₀, _⟩
  rcases E₁ with ⟨hom₁, inv₁, unit₁, counit₁, _⟩
  cases (eq_of_heq hHom)
  cases (eq_of_heq hInv)
  have hu : unit₀ = unit₁ := Iso.ext (eq_of_heq hUnit)
  have hc : counit₀ = counit₁ := Iso.ext (eq_of_heq hCounit)
  cases hu
  cases hc
  rfl

end CategoryTheory.Bicategory.Equivalence
