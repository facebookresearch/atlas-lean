/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.OriginalEquivalenceCaps
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.OriginalEquivalenceCaps
import Batteries.Tactic.Lint

/-!
# Actual whole CoreFD equivalence-lifting owner integrity

All sixteen authored definition/proof bodies and types are inspected in the
actual imported module. Standard axioms, no sorry, exact module ownership
and unskipped unusedArguments with zero findings are required.
No candidate construction is copied by this guard.
-/

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let owner := `MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.OriginalEquivalenceCaps
  let some idx := env.getModuleIdx? owner |
    throwError "Core reflection owner missing"
  let ns := `CategoryTheory.Pseudofunctor.OriginalEquivalenceCaps
  let expected : Array (Lean.Name × Bool) := #[
    (Lean.Name.str ns "adjointifyCounit_preservesCaps", false),
    (Lean.Name.str ns "unit_forwardTransport", false),
    (Lean.Name.str ns "counit_forwardTransport", false),
    (Lean.Name.str ns "iso_endpointTransport", false),
    (Lean.Name.str ns "point", true),
    (Lean.Name.str ns "point_unit", false),
    (Lean.Name.str ns "point_counit", false),
    (Lean.Name.str ns "equivProdMap_inv_app", false),
    (Lean.Name.str ns "equivProdMap_unit_app", false),
    (Lean.Name.str ns "equivProdMap_counit_app", false),
    (Lean.Name.str ns "equivProdMap_inverseNaturality", false),
    (Lean.Name.str ns "equivProdMap_inv", false),
    (Lean.Name.str ns "equivProdMap_unit_hom_app", false),
    (Lean.Name.str ns "equivProdMap_unit_inv_app", false),
    (Lean.Name.str ns "equivProdMap_counit_hom_app", false),
    (Lean.Name.str ns "equivProdMap_counit_inv_app", false),
  ]
  let checks ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if checks.size != 1 then throwError "Core reflection linter missing"
  for check in checks do
    if check.name != `unusedArguments then throwError "Core reflection linter mismatch"
  let mut seen : Array Lean.Name := #[]
  for (name, info) in env.constants.toList do
    if env.getModuleIdxFor? name != some idx then continue
    if env.isAutoDecl name || env.isProjectionFn name then continue
    match info with
    | .ctorInfo _ | .recInfo _ => continue
    | _ => pure ()
    let actual := Lean.privateToUserName name
    let some (_, isDef) := expected.find? (fun p => p.1 == actual) |
      throwError "Core reflection unlisted authored declaration {name}"
    if seen.contains actual then throwError "Core reflection duplicate target {name}"
    seen := seen.push actual
    if info.isUnsafe || info.isPartial || info.type.hasSorry then
      throwError "Core reflection unsafe/open type {name}"
    match info with
    | .defnInfo d =>
        if !isDef || d.value.hasSorry then throwError "Core reflection invalid body {name}"
    | .thmInfo t =>
        if isDef || t.value.hasSorry then throwError "Core reflection invalid proof {name}"
    | _ => throwError "Core reflection authored body missing {name}"
    for ax in (← Lean.collectAxioms name) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains ax then
        throwError "Core reflection nonstandard axiom {name}: {ax}"
    if Lean.Linter.isDeprecated env name ||
        !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments name) then
      throwError "Core reflection body/linter skipped {name}"
    let results ← Batteries.Tactic.Lint.lintCore #[name] checks
    if results.size != 1 then throwError "Core reflection unused result missing {name}"
    for (check, findings) in results do
      if check.name != `unusedArguments || !findings.isEmpty then
        throwError "Core reflection unused arguments {name}: {findings.size}"
    let status := "actual body/type/Std3/noSkip/unused0"
    Lean.logInfo m!"Core reflection {name}: {status}"
  if seen.size != expected.size then throwError "Core reflection incomplete owner census"
  for (name, _) in expected do
    if !seen.contains name then throwError "Core reflection target missing {name}"
  Lean.logInfo "Core reflection: all16 authored bodies verified"
