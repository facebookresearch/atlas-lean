/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransExt

/-! Whole modification extensionality across equal pseudofunctor endpoints. -/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory

open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
  {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- Whole modifications retain all component data
across equal functor and transformation endpoints. -/
theorem Hom.hext_at_functors {P₀ P₁ Q₀ Q₁ : A ⥤ᵖ D}
    (hP : P₀ = P₁) (hQ : Q₀ = Q₁)
    {η₀ θ₀ : P₀ ⟶ Q₀} {η₁ θ₁ : P₁ ⟶ Q₁}
    (hη : HEq η₀ η₁) (hθ : HEq θ₀ θ₁)
    (Γ₀ : η₀ ⟶ θ₀) (Γ₁ : η₁ ⟶ θ₁)
    (hApp : ∀ a : A, HEq (Γ₀.as.app a) (Γ₁.as.app a)) : HEq Γ₀ Γ₁ := by
  subst hP
  subst hQ
  exact Hom.hext (eq_of_heq hη) (eq_of_heq hθ) hApp

end CategoryTheory.Pseudofunctor.StrongTrans
