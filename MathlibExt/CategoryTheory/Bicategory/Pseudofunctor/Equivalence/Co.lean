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
public import MathlibExt.CategoryTheory.Bicategory.Duality.Co.Equivalence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Co
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Hom.Co
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App

/-!
# The `co` dual of a pseudofunctor equivalence

Given an adjoint equivalence of pseudofunctors `e : F ≌ G`, this module
constructs its 2-cell dual `F.co ≌ G.co`.

The hom and inv strong transformations are `e.hom.co` and `e.inv.co`,
preserving direction. Modifications reverse under `Co`, so the unit and
counit are obtained by applying `Hom.co` to the inverse and forward
components of the original unit and counit, swapping `hom`/`inv`. The
identity and composition laws for `Hom.co` give the iso laws. The triangle
identity is pointwise: after `ext a`, it reduces to the triangle identity of
`(appEquiv e (Co.unob a)).co`, the `Co`-dual of the objectwise equivalence.

## Main definitions

* `CategoryTheory.Pseudofunctor.equivalenceCo` – the `co` dual of a
  pseudofunctor equivalence, `Equivalence F G → Equivalence F.co G.co`.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F G : A ⥤ᵖ D}

namespace Pseudofunctor

/-- The 2-cell dual of an adjoint equivalence of pseudofunctors.

`e : F ≌ G` gives `F.co ≌ G.co`. The forward and backward strong
transformations are `StrongTrans.co e.hom` and `StrongTrans.co e.inv`.
The unit and counit swap `hom`/`inv` after applying `Hom.co`, because
`Hom.co` reverses direction. -/
def equivalenceCo (e : Bicategory.Equivalence F G) :
    Bicategory.Equivalence F.co G.co where
  hom := StrongTrans.co e.hom
  inv := StrongTrans.co e.inv
  unit :=
    { hom := StrongTrans.Hom.co e.unit.inv
      inv := StrongTrans.Hom.co e.unit.hom
      hom_inv_id :=
        (StrongTrans.Hom.co_comp e.unit.hom e.unit.inv).symm.trans
          ((congrArg StrongTrans.Hom.co e.unit.hom_inv_id).trans
            (StrongTrans.Hom.co_id _))
      inv_hom_id :=
        (StrongTrans.Hom.co_comp e.unit.inv e.unit.hom).symm.trans
          ((congrArg StrongTrans.Hom.co e.unit.inv_hom_id).trans
            (StrongTrans.Hom.co_id _)) }
  counit :=
    { hom := StrongTrans.Hom.co e.counit.inv
      inv := StrongTrans.Hom.co e.counit.hom
      hom_inv_id :=
        (StrongTrans.Hom.co_comp e.counit.hom e.counit.inv).symm.trans
          ((congrArg StrongTrans.Hom.co e.counit.hom_inv_id).trans
            (StrongTrans.Hom.co_id _))
      inv_hom_id :=
        (StrongTrans.Hom.co_comp e.counit.inv e.counit.hom).symm.trans
          ((congrArg StrongTrans.Hom.co e.counit.inv_hom_id).trans
            (StrongTrans.Hom.co_id _)) }
  left_triangle := by
    ext a
    exact Bicategory.Equivalence.left_triangle_hom
      (Bicategory.Equivalence.co (Bicategory.Equivalence.appEquiv e (Co.unob a)))

end Pseudofunctor

end CategoryTheory
