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
public import MathlibExt.CategoryTheory.Bicategory.Duality.Coop.Equivalence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Coop
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Coop.Composition
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Hom.Coop
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Coop.Units

/-!
# The `coop` dual of a pseudofunctor equivalence

Given an adjoint equivalence of pseudofunctors `e : F ≌ G`, this module
constructs its bidual `G.coop ≌ F.coop`.

The hom and inv strong transformations are `e.hom.coop` and `e.inv.coop`,
preserving direction under reversal. The unit and counit modifications are
obtained from the helpers `coopUnitHom`, `coopUnitInv`, `coopCounitHom`,
`coopCounitInv`, whose components are those of `e`'s counit and unit at
`Coop.unob`. The isomorphism laws follow pointwise from the corresponding
laws of `e`, and the triangle identity reduces pointwise to the triangle
identity of the objectwise equivalence `(appEquiv e (Coop.unob a)).coop`.

## Main definitions

* `CategoryTheory.Pseudofunctor.equivalenceCoop` – the `coop` dual of a
  pseudofunctor equivalence, `Equivalence F G → Equivalence G.coop F.coop`.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open Pseudofunctor.StrongTrans
open scoped Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F G : A ⥤ᵖ D}

namespace Pseudofunctor

/-- The bidual of an adjoint equivalence of pseudofunctors.

`e : F ≌ G` gives `G.coop ≌ F.coop`. The forward and backward strong
transformations are `StrongTrans.coop e.hom` and `StrongTrans.coop e.inv`.
The unit and counit are assembled from `coopUnitHom`, `coopUnitInv`,
`coopCounitHom`, `coopCounitInv`. -/
def equivalenceCoop (e : Bicategory.Equivalence F G) :
    Bicategory.Equivalence G.coop F.coop where
  hom := StrongTrans.coop e.hom
  inv := StrongTrans.coop e.inv
  unit :=
    { hom := coopUnitHom e
      inv := coopUnitInv e
      hom_inv_id := by
        apply homCategory.ext
        intro a
        have h := congrArg (fun m => (Hom.as m).app (Coop.unob a))
          e.counit.inv_hom_id
        have h1 : (coopUnitHom e ≫ coopUnitInv e).as.app a =
            (e.counit.inv ≫ e.counit.hom).as.app (Coop.unob a) := rfl
        have h2 : (Hom.as (𝟙 (𝟙 G.coop : G.coop ⟶ G.coop))).app a =
            (Hom.as (𝟙 (𝟙 G : G ⟶ G))).app (Coop.unob a) := rfl
        rw [h1, h2]
        exact h
      inv_hom_id := by
        apply homCategory.ext
        intro a
        have h := congrArg (fun m => (Hom.as m).app (Coop.unob a))
          e.counit.hom_inv_id
        have h1 : (coopUnitInv e ≫ coopUnitHom e).as.app a =
            (e.counit.hom ≫ e.counit.inv).as.app (Coop.unob a) := rfl
        have h2 :
            (Hom.as (𝟙 (StrongTrans.coop e.hom ≫ StrongTrans.coop e.inv))).app a =
            (Hom.as (𝟙 (e.inv ≫ e.hom))).app (Coop.unob a) := rfl
        rw [h1, h2]
        exact h
    }
  counit :=
    { hom := coopCounitHom e
      inv := coopCounitInv e
      hom_inv_id := by
        apply homCategory.ext
        intro a
        have h := congrArg (fun m => (Hom.as m).app (Coop.unob a))
          e.unit.inv_hom_id
        have h1 : (coopCounitHom e ≫ coopCounitInv e).as.app a =
            (e.unit.inv ≫ e.unit.hom).as.app (Coop.unob a) := rfl
        have h2 :
            (Hom.as (𝟙 (StrongTrans.coop e.inv ≫ StrongTrans.coop e.hom))).app a =
            (Hom.as (𝟙 (e.hom ≫ e.inv))).app (Coop.unob a) := rfl
        rw [h1, h2]
        exact h
      inv_hom_id := by
        apply homCategory.ext
        intro a
        have h := congrArg (fun m => (Hom.as m).app (Coop.unob a))
          e.unit.hom_inv_id
        have h1 : (coopCounitInv e ≫ coopCounitHom e).as.app a =
            (e.unit.hom ≫ e.unit.inv).as.app (Coop.unob a) := rfl
        have h2 : (Hom.as (𝟙 (𝟙 F.coop : F.coop ⟶ F.coop))).app a =
            (Hom.as (𝟙 (𝟙 F : F ⟶ F))).app (Coop.unob a) := rfl
        rw [h1, h2]
        exact h
    }
  left_triangle := by
    ext a
    exact Bicategory.Equivalence.left_triangle_hom
      (Bicategory.Equivalence.coop (Bicategory.Equivalence.appEquiv e (Coop.unob a)))

end Pseudofunctor

end CategoryTheory
