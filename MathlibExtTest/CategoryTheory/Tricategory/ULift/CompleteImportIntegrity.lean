/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.Coherence
import MathlibExt.CategoryTheory.Bicategory.ULift.Strict
import MathlibExtTest.CategoryTheory.Bicategory.Equivalence.EqToHomTests
import MathlibExtTest.CategoryTheory.Bicategory.Pseudofunctor.Prod.CoherenceTests
import MathlibExtTest.CategoryTheory.Tricategory.ULift.Struct

/-!
# Independent universe-lift import and strictness clients

The strictness client retains three source universes and three independently
chosen lift universes. Product reassociation is checked on arbitrary
pseudofunctors with independent source and target bicategory universes.
-/

namespace CategoryTheory.Bicategory

universe w v u wL vL uL

example (B : Type u) (b : Bicategory.{w, v} B) (s : @Bicategory.Strict B b) :
    let bL := universeLiftBicategory.{w, v, u, wL, vL, uL} B b
    @Bicategory.Strict (ULift.{uL} B) bL :=
  universeLift_strict.{w, v, u, wL, vL, uL} B b s

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor.UniverseLiftTests

open Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄ w₅ v₅ u₅ w₆ v₆ u₆ w₇ v₇ u₇

variable {P : Type u₁} [Bicategory.{w₁, v₁} P]
  {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {R : Type u₃} [Bicategory.{w₃, v₃} R]
  {P' : Type u₄} [Bicategory.{w₄, v₄} P'] {Q' : Type u₅} [Bicategory.{w₅, v₅} Q']
  {R' : Type u₆} [Bicategory.{w₆, v₆} R'] {S : Type u₇} [Bicategory.{w₇, v₇} S]

example (F : P ⥤ᵖ P') (G : Q ⥤ᵖ Q') (H : R ⥤ᵖ R') :
    (prodMap F (prodMap G H)).comp (unassoc P' Q' R') =
      (unassoc P Q R).comp (prodMap (prodMap F G) H) :=
  ProductAssociationRecords.unassoc_prodMap F G H

example (F : P ⥤ᵖ P') (G : Q ⥤ᵖ Q') (H : R ⥤ᵖ R') (L : ((P' × Q') × R') ⥤ᵖ S) :
    (unassoc P Q R).comp ((prodMap (prodMap F G) H).comp L) =
      (prodMap F (prodMap G H)).comp ((unassoc P' Q' R').comp L) :=
  ProductAssociationRecords.unassoc_prodMap_assoc F G H L

end CategoryTheory.Pseudofunctor.UniverseLiftTests

#print axioms CategoryTheory.Bicategory.universeLift_strict
#print axioms CategoryTheory.Pseudofunctor.ProductAssociationRecords.unassoc_prodMap
#print axioms CategoryTheory.Pseudofunctor.ProductAssociationRecords.unassoc_prodMap_assoc

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[``CategoryTheory.Bicategory.universeLift_strict,
    ``CategoryTheory.Pseudofunctor.prodMap_comp,
    ``CategoryTheory.Pseudofunctor.prodMap_id_comp,
    ``CategoryTheory.Pseudofunctor.prodMap_comp_id,
    ``CategoryTheory.Pseudofunctor.prodMap_comp_swap,
    ``CategoryTheory.Pseudofunctor.prodMap_comp_swap_assoc,
    ``CategoryTheory.Pseudofunctor.sectR_comp_swap,
    ``CategoryTheory.Pseudofunctor.sectL_comp_swap,
    ``CategoryTheory.Pseudofunctor.unassoc_swap,
    ``CategoryTheory.Pseudofunctor.unassoc_swap_assoc,
    ``CategoryTheory.Pseudofunctor.prodMap_swap_swap,
    ``CategoryTheory.Pseudofunctor.prodMap_swap_swap_assoc,
    ``CategoryTheory.Pseudofunctor.ProductAssociationRecords.unassoc_prodMap,
    ``CategoryTheory.Pseudofunctor.ProductAssociationRecords.unassoc_prodMap_assoc]
  if declarations.size != 14 || declarations.toList.eraseDups.length != 14 then
    throwError "expected fourteen distinct strictness and product-coherence declarations"
  for declarationName in declarations do
    let axioms ← Lean.collectAxioms declarationName
    for axiomName in axioms do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains axiomName then
        throwError "unexpected axiom {axiomName} in {declarationName}"
