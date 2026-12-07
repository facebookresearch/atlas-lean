/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoApp
import Mathlib.CategoryTheory.EqToHom
import Batteries.Tactic.Lint

/-!
# The native component functor as a public interface

These clients retain six independently free source/target levels and arbitrary
modifications. The whole mapIso agrees with the existing modIsoApp; equality
boundaries are compared in the native category on strong transformations.
-/

namespace CategoryTheory.Pseudofunctor.StrongTrans.ModIsoAppTests

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wB vB uB wC vC uC

variable {B : Type uB} [instB : Bicategory.{wB, vB} B]
variable {C : Type uC} [instC : Bicategory.{wC, vC} C]

example (F G : Pseudofunctor B C) (x : B) :
    @Functor
      (@StrongTrans B instB C instC F G)
      (@StrongTrans.homCategory B instB C instC F G)
      (F.obj x ⟶ G.obj x)
      (@Bicategory.homCategory C instC (F.obj x) (G.obj x)) :=
  @appFunctor B instB C instC F G x

example (F G : Pseudofunctor B C) (x : B)
    (eta : @StrongTrans B instB C instC F G) :
    @Functor.obj
      (@StrongTrans B instB C instC F G)
      (@StrongTrans.homCategory B instB C instC F G)
      (F.obj x ⟶ G.obj x)
      (@Bicategory.homCategory C instC (F.obj x) (G.obj x))
      (@appFunctor B instB C instC F G x) eta = eta.app x :=
  appFunctor_obj F G x eta

example (F G : Pseudofunctor B C) (x : B)
    {eta theta : @StrongTrans B instB C instC F G}
    (Gamma : @StrongTrans.Hom B instB C instC F G eta theta) :
    @Functor.map
      (@StrongTrans B instB C instC F G)
      (@StrongTrans.homCategory B instB C instC F G)
      (F.obj x ⟶ G.obj x)
      (@Bicategory.homCategory C instC (F.obj x) (G.obj x))
      (@appFunctor B instB C instC F G x) eta theta Gamma = Gamma.as.app x :=
  appFunctor_map F G x Gamma

example (F G : Pseudofunctor B C) (x : B)
    {eta theta : @StrongTrans B instB C instC F G}
    (I : @Iso (@StrongTrans B instB C instC F G)
      (@StrongTrans.homCategory B instB C instC F G) eta theta) :
    @Functor.mapIso
      (@StrongTrans B instB C instC F G)
      (@StrongTrans.homCategory B instB C instC F G)
      (F.obj x ⟶ G.obj x)
      (@Bicategory.homCategory C instC (F.obj x) (G.obj x))
      (@appFunctor B instB C instC F G x) eta theta I =
        @Pseudofunctor.modIsoApp B instB C instC F G eta theta I x :=
  appFunctor_mapIso F G x I

local instance modificationCategory (F G : Pseudofunctor B C) :
    Category (@StrongTrans B instB C instC F G) :=
  @StrongTrans.homCategory B instB C instC F G

example (F G : Pseudofunctor B C) (x : B) (eta : StrongTrans F G) :
    (appFunctor F G x).map (𝟙 eta) = 𝟙 ((appFunctor F G x).obj eta) :=
  (appFunctor F G x).map_id eta

example (F G : Pseudofunctor B C) (x : B)
    {eta theta iota : StrongTrans F G}
    (Gamma : eta ⟶ theta) (Delta : theta ⟶ iota) :
    (appFunctor F G x).map (Gamma ≫ Delta) =
      (appFunctor F G x).map Gamma ≫ (appFunctor F G x).map Delta :=
  (appFunctor F G x).map_comp Gamma Delta

example (F G : Pseudofunctor B C) (x : B)
    {eta theta : StrongTrans F G} (I : eta ≅ theta) :
    ((appFunctor F G x).mapIso I).hom ≫ ((appFunctor F G x).mapIso I).inv =
      𝟙 ((appFunctor F G x).obj eta) :=
  ((appFunctor F G x).mapIso I).hom_inv_id

example (F G : Pseudofunctor B C) (x : B)
    {eta theta : StrongTrans F G} (I : eta ≅ theta) :
    ((appFunctor F G x).mapIso I).inv ≫ ((appFunctor F G x).mapIso I).hom =
      𝟙 ((appFunctor F G x).obj theta) :=
  ((appFunctor F G x).mapIso I).inv_hom_id

example (F G : Pseudofunctor B C) (x : B)
    (eta theta : StrongTrans F G) (h : eta = theta) :
    (appFunctor F G x).map (eqToHom h) =
      eqToHom (congrArg (fun z : StrongTrans F G => z.app x) h) :=
  eqToHom_map (appFunctor F G x) h

example (F G : Pseudofunctor B C) (x : B)
    (eta theta : StrongTrans F G) (h : eta = theta) :
    (appFunctor F G x).mapIso (eqToIso h) =
      eqToIso (congrArg (fun z : StrongTrans F G => z.app x) h) :=
  eqToIso_map (appFunctor F G x) h

example (F G : Pseudofunctor B C) (x : B)
    {eta theta : StrongTrans F G} (I : eta ≅ theta) :
    (Pseudofunctor.modIsoApp I x).hom ≫ (Pseudofunctor.modIsoApp I x).inv =
      𝟙 (eta.app x) :=
  (Pseudofunctor.modIsoApp I x).hom_inv_id

example (F G : Pseudofunctor B C) (x : B)
    {eta theta : StrongTrans F G} (I : eta ≅ theta)
    (r : theta.app x ⟶ eta.app x) (h : I.hom.as.app x ≫ r = 𝟙 _) :
    I.inv.as.app x = r :=
  Pseudofunctor.inv_as_app_eq I x h

-- Whole mapIso projection keeps the actual forward modification.
example (F G : Pseudofunctor B C) (x : B)
    {eta theta : StrongTrans F G} (I : eta ≅ theta) :
    ((appFunctor F G x).mapIso I).hom = I.hom.as.app x := by
  rw [appFunctor_mapIso]
  rfl

-- The backward modification is preserved, not reconstructed from a point premise.
example (F G : Pseudofunctor B C) (x : B)
    {eta theta : StrongTrans F G} (I : eta ≅ theta) :
    ((appFunctor F G x).mapIso I).inv = I.inv.as.app x := by
  rw [appFunctor_mapIso]
  rfl

example (F G : Pseudofunctor B C) (x : B)
    {eta theta : StrongTrans F G} (I : eta ≅ theta) :
    (Pseudofunctor.modIsoApp I x).inv = I.inv.as.app x :=
  rfl

example (F G : Pseudofunctor B C) (x : B)
    {eta theta : StrongTrans F G} (I : eta ≅ theta) :
    (Pseudofunctor.modIsoApp I x).inv ≫ (Pseudofunctor.modIsoApp I x).hom =
      𝟙 (theta.app x) :=
  (Pseudofunctor.modIsoApp I x).inv_hom_id

-- These compare complete mapped Isos, including their native inverse choices.
example (F G : Pseudofunctor B C) (x : B)
    {eta theta : StrongTrans F G} (I : eta ≅ theta) :
    (appFunctor F G x).mapIso I.symm = ((appFunctor F G x).mapIso I).symm :=
  Functor.mapIso_symm (appFunctor F G x) I

example (F G : Pseudofunctor B C) (x : B)
    {eta theta iota : StrongTrans F G} (I : eta ≅ theta) (J : theta ≅ iota) :
    (appFunctor F G x).mapIso (I ≪≫ J) =
      (appFunctor F G x).mapIso I ≪≫ (appFunctor F G x).mapIso J :=
  Functor.mapIso_trans (appFunctor F G x) I J

-- Freely quantified equality paths in the actual native modification category.
example (F G : Pseudofunctor B C) (x : B)
    (eta theta iota : StrongTrans F G) (h : eta = theta) (h' : theta = iota) :
    (appFunctor F G x).map (eqToHom h) ≫ (appFunctor F G x).map (eqToHom h') =
      (appFunctor F G x).map (eqToHom (h.trans h')) :=
  eqToHom_map_comp (appFunctor F G x) h h'

example (F G : Pseudofunctor B C) (x : B)
    (eta theta iota : StrongTrans F G) (h : eta = theta) (h' : theta = iota) :
    (appFunctor F G x).mapIso (eqToIso h) ≪≫
        (appFunctor F G x).mapIso (eqToIso h') =
      (appFunctor F G x).mapIso (eqToIso (h.trans h')) :=
  eqToIso_map_trans (appFunctor F G x) h h'

end CategoryTheory.Pseudofunctor.StrongTrans.ModIsoAppTests

#check @CategoryTheory.Pseudofunctor.StrongTrans.appFunctor
#check @CategoryTheory.Pseudofunctor.StrongTrans.appFunctor_obj
#check @CategoryTheory.Pseudofunctor.StrongTrans.appFunctor_map
#check @CategoryTheory.Pseudofunctor.StrongTrans.appFunctor_mapIso

#print axioms CategoryTheory.Pseudofunctor.StrongTrans.appFunctor
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.appFunctor_obj
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.appFunctor_map
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.appFunctor_mapIso

#check @CategoryTheory.Pseudofunctor.modIsoApp
#check @CategoryTheory.Pseudofunctor.inv_as_app_eq
#print axioms CategoryTheory.Pseudofunctor.modIsoApp
#print axioms CategoryTheory.Pseudofunctor.inv_as_app_eq

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[
    ``CategoryTheory.Pseudofunctor.modIsoApp,
    ``CategoryTheory.Pseudofunctor.inv_as_app_eq,
    ``CategoryTheory.Pseudofunctor.StrongTrans.appFunctor,
    ``CategoryTheory.Pseudofunctor.StrongTrans.appFunctor_obj,
    ``CategoryTheory.Pseudofunctor.StrongTrans.appFunctor_map,
    ``CategoryTheory.Pseudofunctor.StrongTrans.appFunctor_mapIso]
  if declarations.size != 6 || declarations.toList.eraseDups.length != 6 then
    throwError "component functor audit requires six distinct public owners"
  for declarationName in declarations do
    let axioms ← Lean.collectAxioms declarationName
    for axiomName in axioms do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains axiomName then
        throwError "unexpected axiom {axiomName} in {declarationName}"
  let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  let results ← Batteries.Tactic.Lint.lintCore declarations linters
  for (_, findings) in results do
    if !findings.isEmpty then
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
  Lean.logInfo m!"public component functor audit: {declarations.size} passed"
