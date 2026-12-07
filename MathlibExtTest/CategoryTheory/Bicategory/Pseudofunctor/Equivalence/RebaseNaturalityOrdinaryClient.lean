/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.RebaseNaturality

/-!
# Ordinary clients of the rebased inverse naturality square
-/

namespace CategoryTheory.Pseudofunctor.RebaseNaturalityOrdinaryClient

open CategoryTheory CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-! The inverse naturality square is retained under a two-endpoint rebase. -/

example {P₀ P₁ Q₀ Q₁ : A ⥤ᵖ D} (hp : P₀ = P₁) (hq : Q₀ = Q₁)
    (E : Bicategory.Equivalence P₁ Q₁) {x y : A} (f : x ⟶ y) :
    HEq ((Bicategory.Equivalence.rebase hp hq E).inv.naturality f)
      (E.inv.naturality f) :=
  Pseudofunctor.rebase_inv_naturality hp hq E f

example {P Q : A ⥤ᵖ D} (E : Bicategory.Equivalence P Q) {x y : A} (f : x ⟶ y) :
    (Bicategory.Equivalence.rebase rfl rfl E).inv.naturality f = E.inv.naturality f :=
  eq_of_heq (Pseudofunctor.rebase_inv_naturality rfl rfl E f)

/-! Both sides of the same rebased equivalence: the forward square is the
already published companion in `Equivalence.Transport`. -/

example {P₀ P₁ Q₀ Q₁ : A ⥤ᵖ D} (hp : P₀ = P₁) (hq : Q₀ = Q₁)
    (E : Bicategory.Equivalence P₁ Q₁) {x y : A} (f : x ⟶ y) :
    HEq ((Bicategory.Equivalence.rebase hp hq E).hom.naturality f)
        (E.hom.naturality f) ∧
      HEq ((Bicategory.Equivalence.rebase hp hq E).inv.naturality f)
        (E.inv.naturality f) :=
  ⟨Pseudofunctor.rebase_hom_naturality hp hq E f,
    Pseudofunctor.rebase_inv_naturality hp hq E f⟩

#print axioms CategoryTheory.Pseudofunctor.rebase_inv_naturality

end CategoryTheory.Pseudofunctor.RebaseNaturalityOrdinaryClient
