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

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport
/-!
# Transport of pseudofunctor equivalences tests

Generic compile-time consumers pinning `rebase_hom_naturality` endpoints and axiom budget.
-/
namespace CategoryTheory.Pseudofunctor.TransportTests

open CategoryTheory CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
variable {P₀ P₁ Q₀ Q₁ : A ⥤ᵖ D} (hp : P₀ = P₁) (hq : Q₀ = Q₁)
variable (E : Bicategory.Equivalence P₁ Q₁) {x y : A} (f : x ⟶ y)

-- Endpoint type pins heterogeneous equality well-typed (qualified)
example : HEq ((Bicategory.Equivalence.rebase hp hq E).hom.naturality f)
    (E.hom.naturality f) :=
  Pseudofunctor.rebase_hom_naturality hp hq E f

-- Axiom budget
#print axioms Pseudofunctor.rebase_hom_naturality

end CategoryTheory.Pseudofunctor.TransportTests
