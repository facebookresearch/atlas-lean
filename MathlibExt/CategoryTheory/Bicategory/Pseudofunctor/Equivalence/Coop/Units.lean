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
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Coop.Composition
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.StrongTrans.Hom.Coop

/-!
# Unit and counit helpers for the `coop` dual of a pseudofunctor equivalence

For `e : Equivalence F G`, the `coop` dual reverses the direction of
1-cells, producing `Equivalence G.coop F.coop`.  The four helpers below
build the unit and counit modifications at the exact types demanded by
`equivalenceCoop`, avoiding any equality-transport bridge.

Construction principle:

* the components are the components of `e`'s unit/counit at `Coop.unob`;
* the naturality obligation for a composite `coop ? ≫ coop ?` is reduced
  to that of a single `coop` via `coop_comp_naturality`;
* the reduced naturality is exactly `(Hom.coop _).as.naturality`.

Only the four helpers are provided here; the final `Equivalence`
assembly lives downstream.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Category

universe w₁ v₁ u₁ w₂ v₂ u₂

section CoopUnits

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F G : A ⥤ᵖ D}

open Pseudofunctor.StrongTrans
open scoped Pseudofunctor.StrongTrans

/-- Unit forward modification for the `coop` dual: `𝟙 (G.coop) ⟶ coop e.hom ≫ coop e.inv`.

Built at the target type, with component `e.counit.hom` at `Coop.unob` and
naturality discharged by `coop_comp_naturality` and `Hom.coop`. -/
def coopUnitHom (e : Bicategory.Equivalence F G) :
    (𝟙 G.coop : G.coop ⟶ G.coop) ⟶
      Pseudofunctor.StrongTrans.coop e.hom ≫ Pseudofunctor.StrongTrans.coop e.inv :=
  ⟨{ app := fun a => e.counit.hom.as.app (Coop.unob a)
     naturality := fun {a b} f => by
       have hN : ((Pseudofunctor.StrongTrans.coop e.hom ≫
           Pseudofunctor.StrongTrans.coop e.inv).naturality f).hom
               = ((Pseudofunctor.StrongTrans.coop (e.inv ≫ e.hom)).naturality f).hom :=
         (coop_comp_naturality e.inv e.hom f).symm
       rw [hN]
       exact (Hom.coop e.counit.hom).as.naturality f }⟩

/-- Unit inverse modification for the `coop` dual:
`coop e.hom ≫ coop e.inv ⟶ 𝟙 (G.coop)`. -/
def coopUnitInv (e : Bicategory.Equivalence F G) :
    (Pseudofunctor.StrongTrans.coop e.hom ≫ Pseudofunctor.StrongTrans.coop e.inv)
      ⟶ (𝟙 G.coop : G.coop ⟶ G.coop) :=
  ⟨{ app := fun a => e.counit.inv.as.app (Coop.unob a)
     naturality := fun {a b} f => by
       have hN : ((Pseudofunctor.StrongTrans.coop e.hom ≫
           Pseudofunctor.StrongTrans.coop e.inv).naturality f).hom
               = ((Pseudofunctor.StrongTrans.coop (e.inv ≫ e.hom)).naturality f).hom :=
         (coop_comp_naturality e.inv e.hom f).symm
       rw [hN]
       exact (Hom.coop e.counit.inv).as.naturality f }⟩

/-- Counit forward modification for the `coop` dual:
`coop e.inv ≫ coop e.hom ⟶ 𝟙 (F.coop)`. -/
def coopCounitHom (e : Bicategory.Equivalence F G) :
    (Pseudofunctor.StrongTrans.coop e.inv ≫ Pseudofunctor.StrongTrans.coop e.hom)
      ⟶ (𝟙 F.coop : F.coop ⟶ F.coop) :=
  ⟨{ app := fun a => e.unit.hom.as.app (Coop.unob a)
     naturality := fun {a b} f => by
       have hN : ((Pseudofunctor.StrongTrans.coop e.inv ≫
           Pseudofunctor.StrongTrans.coop e.hom).naturality f).hom
               = ((Pseudofunctor.StrongTrans.coop (e.hom ≫ e.inv)).naturality f).hom :=
         (coop_comp_naturality e.hom e.inv f).symm
       rw [hN]
       exact (Hom.coop e.unit.hom).as.naturality f }⟩

/-- Counit inverse modification for the `coop` dual:
`𝟙 (F.coop) ⟶ coop e.inv ≫ coop e.hom`. -/
def coopCounitInv (e : Bicategory.Equivalence F G) :
    (𝟙 F.coop : F.coop ⟶ F.coop) ⟶
      Pseudofunctor.StrongTrans.coop e.inv ≫ Pseudofunctor.StrongTrans.coop e.hom :=
  ⟨{ app := fun a => e.unit.inv.as.app (Coop.unob a)
     naturality := fun {a b} f => by
       have hN : ((Pseudofunctor.StrongTrans.coop e.inv ≫
           Pseudofunctor.StrongTrans.coop e.hom).naturality f).hom
               = ((Pseudofunctor.StrongTrans.coop (e.hom ≫ e.inv)).naturality f).hom :=
         (coop_comp_naturality e.hom e.inv f).symm
       rw [hN]
       exact (Hom.coop e.unit.inv).as.naturality f }⟩

end CoopUnits

end CategoryTheory
