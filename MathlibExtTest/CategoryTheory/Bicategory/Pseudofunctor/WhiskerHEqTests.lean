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

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndpointTransport
import Batteries.Tactic.Lint

/-!
# Whole whiskering across dependent endpoint equalities

Left and right whiskering preserve complete strong transformations across
arbitrary equalities of their source and target pseudofunctors.
-/

namespace CategoryTheory

open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

example (F : Pseudofunctor A B) {G0 G1 H0 H1 : Pseudofunctor B C}
    (hG : G0 = G1) (hH : H0 = H1)
    {eta0 : Pseudofunctor.StrongTrans G0 H0}
    (eta1 : Pseudofunctor.StrongTrans G1 H1) (hEta : HEq eta0 eta1) :
    HEq (Pseudofunctor.pfWhiskerLeft F eta0)
      (Pseudofunctor.pfWhiskerLeft F eta1) :=
  Pseudofunctor.pfWhiskerLeft_heq_of_endpoint_eqs F hG hH eta1 hEta

example {F0 F1 G0 G1 : Pseudofunctor A B}
    (hF : F0 = F1) (hG : G0 = G1)
    {eta0 : Pseudofunctor.StrongTrans F0 G0}
    (eta1 : Pseudofunctor.StrongTrans F1 G1)
    (hEta : HEq eta0 eta1) (H : Pseudofunctor B C) :
    HEq (Pseudofunctor.pfWhiskerRight eta0 H)
      (Pseudofunctor.pfWhiskerRight eta1 H) :=
  Pseudofunctor.pfWhiskerRight_heq_of_endpoint_eqs hF hG eta1 hEta H

#check @Pseudofunctor.pfWhiskerLeft_heq_of_endpoint_eqs
#check @Pseudofunctor.pfWhiskerRight_heq_of_endpoint_eqs

#print axioms Pseudofunctor.pfWhiskerLeft_heq_of_endpoint_eqs
#print axioms Pseudofunctor.pfWhiskerRight_heq_of_endpoint_eqs

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[``Pseudofunctor.pfWhiskerLeft_heq_of_endpoint_eqs,
    ``Pseudofunctor.pfWhiskerRight_heq_of_endpoint_eqs]
  if declarations.size != 2 || declarations.toList.eraseDups.length != 2 then
    throwError "whole whiskering HEq consumer audit requires two distinct names"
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
  Lean.logInfo m!"whole whiskering HEq consumer audit: names={declarations.size}"

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[
    ``Pseudofunctor.StrongTrans.transportEndpoints,
    ``Pseudofunctor.StrongTrans.transportEndpoints_heq,
    ``Pseudofunctor.StrongTrans.transportEndpoints_app_heq,
    ``Pseudofunctor.StrongTrans.transportEndpoints_eq_rw,
    ``Pseudofunctor.StrongTrans.app_heq_of_endpoint_eqs,
    ``Pseudofunctor.StrongTrans.Hom.transportEndpoints,
    ``Pseudofunctor.StrongTrans.Hom.transportEndpoints_heq,
    ``Pseudofunctor.StrongTrans.Hom.transportEndpoints_app_heq,
    ``Pseudofunctor.StrongTrans.Hom.app_heq_of_endpoint_eqs,
    ``Pseudofunctor.StrongTrans.transportIsoEndpoints,
    ``Pseudofunctor.StrongTrans.transportIsoEndpoints_heq,
    ``Pseudofunctor.StrongTrans.transportIsoEndpoints_hom_heq,
    ``Pseudofunctor.StrongTrans.iso_hom_heq_of_endpoint_eqs,
    ``Pseudofunctor.StrongTrans.iso_hom_app_heq_of_endpoint_eqs,
    ``Pseudofunctor.StrongTrans.Hom.transportIsoOfHEq_hom_app_heq,
    ``Pseudofunctor.pfWhiskerLeft_heq_of_endpoint_eqs,
    ``Pseudofunctor.pfWhiskerRight_heq_of_endpoint_eqs]
  if declarations.size != 17 || declarations.toList.eraseDups.length != 17 then
    throwError "complete endpoint and whiskering owner audit requires seventeen distinct names"
  for declarationName in declarations do
    let declarationInfo ← Lean.getConstInfo declarationName
    Lean.logInfo m!"checked declaration {declarationInfo.name}"
    let axioms ← Lean.collectAxioms declarationName
    Lean.logInfo m!"{declarationName} axioms: {axioms}"
    for axiomName in axioms do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains axiomName then
        throwError "unexpected axiom {axiomName} in {declarationName}"
  let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  let results ← Batteries.Tactic.Lint.lintCore declarations linters
  for (_, findings) in results do
    if !findings.isEmpty then
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
  Lean.logInfo m!"complete endpoint and whiskering owner audit: names={declarations.size}"

end CategoryTheory
