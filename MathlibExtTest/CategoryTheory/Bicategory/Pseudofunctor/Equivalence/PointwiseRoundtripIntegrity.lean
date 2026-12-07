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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.PointwiseRoundtrip
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.PointwiseRoundtrip
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Basic
import Batteries.Tactic.Lint

/-!
# Whole pointwise adjoint-equivalence reconstruction integrity

All nine generic mathematical declarations are required to retain their
actual complete bodies and types, standard axioms and executed
unused-argument checks. These checks include the original inverse
naturality mate and both entire cap modification reconstructions.
-/

@[expose] public section

namespace CategoryTheory

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let targets := #[
    (``CategoryTheory.Bicategory.Equivalence.eq_of_fields, false),
    (``CategoryTheory.Pseudofunctor.StrongTrans.heq_of_data, false),
    (``CategoryTheory.Pseudofunctor.StrongTrans.modificationIso_heq_of_components, false),
    (``CategoryTheory.Bicategory.Equivalence.eq_of_data_components, false),
    (``CategoryTheory.Pseudofunctor.StrongTrans.pointwiseInverse_appEquiv, false),
    (``CategoryTheory.Pseudofunctor.StrongTrans.pointwiseEquivalence_appEquiv, false),
    (``CategoryTheory.Bicategory.Equivalence.eq_of_hom_appEquiv, false),
    (``CategoryTheory.Bicategory.Equivalence.heq_of_hom_appEquiv, false),
    (``CategoryTheory.Bicategory.Equivalence.heq_of_inv_appEquiv, false)]
  for (target, isDefinition) in targets do
    let info ← Lean.getConstInfo target
    if Lean.isPrivateName target || info.isUnsafe || info.isPartial || info.type.hasSorry then
      throwError "invalid pointwise round-trip integrity declaration type {target}"
    match info with
    | .defnInfo v =>
      if !isDefinition || v.value.hasSorry then
        throwError "invalid pointwise round-trip integrity definition {target}"
    | .thmInfo v =>
      if isDefinition || v.value.hasSorry then
        throwError "invalid pointwise round-trip integrity theorem {target}"
    | _ => throwError "invalid pointwise round-trip integrity declaration kind {target}"
    if env.isAutoDecl target || env.isProjectionFn target ||
        Lean.Linter.isDeprecated env target ||
        !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments target) then
      throwError "pointwise round-trip integrity declaration skipped {target}"
    for ax in (← Lean.collectAxioms target) do
      if ![ ``propext, ``Classical.choice, ``Quot.sound].contains ax then
        throwError "pointwise round-trip integrity nonstandard axiom {ax}"
    let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
    if linters.size != 1 then
      throwError "pointwise round-trip integrity selected linter count"
    for linter in linters do
      if linter.name != `unusedArguments then
        throwError "pointwise round-trip integrity selected linter name"
    let results ← Batteries.Tactic.Lint.lintCore #[target] linters
    if results.size != 1 then
      throwError "pointwise round-trip integrity returned linter count"
    for (linter, findings) in results do
      if linter.name != `unusedArguments || !findings.isEmpty then
        throwError "pointwise round-trip unused-argument findings {target}: {findings.size}"
    Lean.logInfo m!"pointwise round-trip integrity {target}: actual
      body+type/Std3/no-skip/unusedArguments0"


end CategoryTheory
