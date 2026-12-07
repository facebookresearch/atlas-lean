/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.IsoTransport
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.IsoTransport
import Batteries.Tactic.Lint

/-!
# Integrity of all original mapped adjunction Iso transport equations
-/

@[expose] public section

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let ns : Lean.Name := `CategoryTheory.Pseudofunctor
  let targets := #[
    ("mapAdjunction_ofIsoLeft_unit", false),
    ("mapAdjunction_ofIsoLeft_counit", false),
    ("mapAdjunction_ofIsoLeft", false),
    ("mapAdjunction_ofIsoRight_unit", false),
    ("mapAdjunction_ofIsoRight_counit", false),
    ("mapAdjunction_ofIsoRight", false),
    ("mapEquivalenceViaAdjunction_symm_unit", false),
    ("mapEquivalenceViaAdjunction_symm_counit", false),
    ("mapEquivalenceViaAdjunction_symm_adjunction", false)
  ]
  for (suffix, isDefinition) in targets do
    let target := Lean.Name.str ns suffix
    let info ← Lean.getConstInfo target
    if Lean.isPrivateName target || info.isUnsafe || info.isPartial || info.type.hasSorry then
      throwError "invalid mapped Iso transport declaration type {target}"
    match info with
    | .defnInfo v =>
      if !isDefinition || v.value.hasSorry then
        throwError "invalid mapped Iso transport definition {target}"
    | .thmInfo v =>
      if isDefinition || v.value.hasSorry then
        throwError "invalid mapped Iso transport theorem {target}"
    | _ => throwError "invalid mapped Iso transport declaration kind {target}"
    if env.isAutoDecl target || env.isProjectionFn target ||
        Lean.Linter.isDeprecated env target ||
        !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments target) then
      throwError "mapped Iso transport declaration skipped {target}"
    for ax in (← Lean.collectAxioms target) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains ax then
        throwError "mapped Iso transport nonstandard axiom {ax} in {target}"
    let checks ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
    if checks.size != 1 then throwError "mapped Iso transport selected linter count"
    let results ← Batteries.Tactic.Lint.lintCore #[target] checks
    if results.size != 1 then throwError "mapped Iso transport returned linter count"
    for (linter, findings) in results do
      if linter.name != `unusedArguments || !findings.isEmpty then
        throwError "mapped Iso transport unused arguments {target}: {findings.size}"
    Lean.logInfo m!"mapped Iso transport {target}: actual body+type/Std3/noSkip/unused0"
