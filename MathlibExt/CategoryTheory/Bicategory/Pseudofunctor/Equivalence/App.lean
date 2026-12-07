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

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoApp

/-!
# Objectwise equivalence from a pseudofunctor equivalence

An adjoint equivalence of pseudofunctors induces a pointwise adjoint
equivalence at each object of the source bicategory. The construction is
componentwise: the unit and counit are evaluated at the object via
`Pseudofunctor.modIsoApp`, and the triangle identity follows by `congrArg`
application.

## Main definitions

* `CategoryTheory.Bicategory.Equivalence.appEquiv` — the equivalence
  `F.obj a ≌ G.obj a` obtained from `F ≌ G`.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor

open scoped Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F G : A ⥤ᵖ C}

namespace Bicategory

/-- An adjoint equivalence of pseudofunctors is componentwise an adjoint equivalence. -/
def Equivalence.appEquiv (e : _root_.CategoryTheory.Bicategory.Equivalence F G) (a : A) :
    _root_.CategoryTheory.Bicategory.Equivalence (F.obj a) (G.obj a) where
  hom := e.hom.app a
  inv := e.inv.app a
  unit := modIsoApp e.unit a
  counit := modIsoApp e.counit a
  left_triangle :=
    Iso.ext (congrArg (fun m => (Pseudofunctor.StrongTrans.Hom.as m).app a) e.left_triangle_hom)

end Bicategory

end CategoryTheory
