/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrictExt

/-!
# Bundling a specified strict pseudofunctor

A strictness witness on a pseudofunctor gives a Mathlib strict bundle with
exactly that pseudofunctor as its underlying map. Bundling agrees with the
chosen identities and composition of strict pseudofunctors.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe wA vA uA wB vB uB wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B] {C : Type uC} [Bicategory.{wC, vC} C]

namespace Pseudofunctor.IsStrict

/-- Bundle the specified pseudofunctor itself, retaining its maps and both constraint
isomorphisms. -/
def toStrictPseudofunctor {F : A ⥤ᵖ B} (hF : F.IsStrict) : StrictPseudofunctor A B where
  toStrictlyUnitaryPseudofunctor :=
    { toPseudofunctor := F
      map_id := hF.map_id
      mapId_eq_eqToIso := hF.mapId_eq }
  map_comp := hF.map_comp
  mapComp_eq_eqToIso := hF.mapComp_eq

@[simp] theorem toStrictPseudofunctor_toPseudofunctor {F : A ⥤ᵖ B} (hF : F.IsStrict) :
    hF.toStrictPseudofunctor.toPseudofunctor = F := rfl

@[simp] theorem toStrictPseudofunctor_id :
    (isStrict_id (A := A)).toStrictPseudofunctor = StrictPseudofunctor.id A :=
  StrictPseudofunctor.eq_of_toPrelaxFunctor_eq rfl

@[simp] theorem toStrictPseudofunctor_comp {F : A ⥤ᵖ B} {G : B ⥤ᵖ C}
    (hF : F.IsStrict) (hG : G.IsStrict) :
    (IsStrict.comp F G hF hG).toStrictPseudofunctor =
      hF.toStrictPseudofunctor.comp hG.toStrictPseudofunctor :=
  StrictPseudofunctor.eq_of_toPrelaxFunctor_eq rfl

end Pseudofunctor.IsStrict

namespace StrictPseudofunctor

/-- The underlying pseudofunctor of a strict bundle has equality comparison isomorphisms. -/
theorem isStrict (F : StrictPseudofunctor A B) : F.toPseudofunctor.IsStrict where
  map_id := F.map_id
  mapId_eq := F.mapId_eq_eqToIso
  map_comp := F.map_comp
  mapComp_eq := F.mapComp_eq_eqToIso

@[simp] theorem isStrict_toStrictPseudofunctor (F : StrictPseudofunctor A B) :
    F.isStrict.toStrictPseudofunctor = F :=
  eq_of_toPrelaxFunctor_eq rfl

end StrictPseudofunctor

end CategoryTheory
