/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.AppComposition
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Whiskering

/-!
# Pointwise caps of rebased equivalences

The entire chosen adjoint equivalence evaluates at an object, retaining both
unit and counit. This readback preserves all data through endpoint rebasing.
-/

public section

universe wA vA uA wB vB uB

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]

/-- Rebasing preserves the full evaluated adjoint equivalence. Heterogeneous
equality keeps both original object endpoints and category receivers explicit. -/
theorem rebase_appEquiv_heq {P₀ P₁ Q₀ Q₁ : A ⥤ᵖ B}
    (hp : P₀ = P₁) (hq : Q₀ = Q₁) (E : Bicategory.Equivalence P₁ Q₁) (a : A) :
    HEq ((Bicategory.Equivalence.rebase hp hq E).appEquiv a) (E.appEquiv a) := by
  cases hp
  cases hq
  rfl

end CategoryTheory.Pseudofunctor
