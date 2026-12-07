/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality

/-!
# Import checks for equivalence duality

The public umbrella provides both orientations of equivalence and their chosen
unit and counit cells. The tests use unrelated source and target universes.
-/

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

section Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} (e : a ≌ b)

example : Co.of a ≌ Co.of b := e.co
example : Coop.of b ≌ Coop.of a := e.coop

example : e.co.unit.hom = e.unit.inv := rfl
example : e.co.counit.inv = e.counit.hom := rfl
example : e.coop.unit.hom = e.counit.hom := rfl
example : e.coop.counit.inv = e.unit.inv := rfl

example {a' b' : B} (ha : a' = a) (hb : b' = b) : a' ≌ b' :=
  Bicategory.Equivalence.rebase ha hb e

end Bicategory

section Pseudofunctor

open Pseudofunctor Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
variable {D : Type u₂} [Bicategory.{w₂, v₂} D]
variable {F G : A ⥤ᵖ D} (e : Bicategory.Equivalence F G)

example : Bicategory.Equivalence F.co G.co := Pseudofunctor.equivalenceCo e
example : Bicategory.Equivalence G.coop F.coop := Pseudofunctor.equivalenceCoop e

example : (Pseudofunctor.equivalenceCo e).hom = StrongTrans.co e.hom := rfl
example : (Pseudofunctor.equivalenceCoop e).hom = StrongTrans.coop e.hom := rfl

example : (Pseudofunctor.equivalenceCo e).unit.hom = Hom.co e.unit.inv := rfl
example : (Pseudofunctor.equivalenceCo e).counit.inv = Hom.co e.counit.hom := rfl

example : (𝟙 G.coop : G.coop ⟶ G.coop) ⟶ StrongTrans.coop e.hom ≫ StrongTrans.coop e.inv :=
  coopUnitHom e

example : (StrongTrans.coop e.hom ≫ StrongTrans.coop e.inv) ⟶ (𝟙 G.coop : G.coop ⟶ G.coop) :=
  coopUnitInv e

example : (StrongTrans.coop e.inv ≫ StrongTrans.coop e.hom) ⟶ (𝟙 F.coop : F.coop ⟶ F.coop) :=
  coopCounitHom e

example : (𝟙 F.coop : F.coop ⟶ F.coop) ⟶ StrongTrans.coop e.inv ≫ StrongTrans.coop e.hom :=
  coopCounitInv e

example (a : Coop A) : (coopUnitHom e).as.app a = e.counit.hom.as.app (Coop.unob a) := rfl
example (a : Coop A) : (coopUnitInv e).as.app a = e.counit.inv.as.app (Coop.unob a) := rfl
example (a : Coop A) : (coopCounitHom e).as.app a = e.unit.hom.as.app (Coop.unob a) := rfl
example (a : Coop A) : (coopCounitInv e).as.app a = e.unit.inv.as.app (Coop.unob a) := rfl

example (a : A) : F.obj a ≌ G.obj a := Bicategory.Equivalence.appEquiv e a

end Pseudofunctor

end CategoryTheory
