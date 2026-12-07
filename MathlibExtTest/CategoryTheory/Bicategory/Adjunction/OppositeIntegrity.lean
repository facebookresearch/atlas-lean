/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Opposite
import all MathlibExt.CategoryTheory.Bicategory.Adjunction.Opposite
import all MathlibExt.CategoryTheory.Bicategory.Adjunction.Operations
import Batteries.Tactic.Lint

/-!
# Integrity of the opposite adjunction and neutral composite caps

Inspect all seven authored bodies in the opposite owner, including its private
injectivity proof, and both relocated neutral cap proofs in Operations.
-/

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let ns := `CategoryTheory.Bicategory.Adjunction
  let oppositeOwner := `MathlibExt.CategoryTheory.Bicategory.Adjunction.Opposite
  let operationsOwner := `MathlibExt.CategoryTheory.Bicategory.Adjunction.Operations
  let some oppositeIdx := env.getModuleIdx? oppositeOwner |
    throwError "opposite owner missing"
  let some operationsIdx := env.getModuleIdx? operationsOwner |
    throwError "neutral operations owner missing"
  let expected : Array (Lean.Name × Bool) := #[
    (Lean.Name.str ns "oppositeCell_injective", false),
    (Lean.Name.str ns "op1", true),
    (Lean.Name.str ns "op1_unit", false),
    (Lean.Name.str ns "op1_counit", false),
    (Lean.Name.str ns "op1_comp_unit", false),
    (Lean.Name.str ns "op1_comp_counit", false),
    (Lean.Name.str ns "op1_comp", false)]
  let neutral : Array Lean.Name := #[
    Lean.Name.str ns "compUnit_eq_explicit",
    Lean.Name.str ns "compCounit_eq_explicit"]
  let checks ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if checks.size != 1 then throwError "one unusedArguments linter required"
  let mut targets : Array (Lean.Name × Bool) := #[]
  let mut seen : Array Lean.Name := #[]
  for (name, info) in env.constants.toList do
    if env.getModuleIdxFor? name != some oppositeIdx then continue
    if env.isAutoDecl name || env.isProjectionFn name then continue
    match info with
    | .ctorInfo _ | .recInfo _ => continue
    | _ => pure ()
    let user := Lean.privateToUserName name
    let some (_, isDef) := expected.find? (fun e => e.1 == user) |
      throwError "unlisted opposite authored body {name}"
    if seen.contains user then throwError "duplicate opposite target {name}"
    seen := seen.push user
    targets := targets.push (name, isDef)
  if seen.size != expected.size then throwError "incomplete opposite owner census"
  for name in neutral do
    if env.getModuleIdxFor? name != some operationsIdx then
      throwError "neutral cap theorem has the wrong owner {name}"
    targets := targets.push (name, false)
  if targets.size != 9 then throwError "expected seven opposite and two neutral bodies"
  for (name, isDef) in targets do
    let info ← Lean.getConstInfo name
    if info.isUnsafe || info.isPartial || info.type.hasSorry then
      throwError "invalid actual adjunction type {name}"
    match info with
    | .defnInfo d =>
        if !isDef || d.value.hasSorry then throwError "invalid actual adjunction body {name}"
    | .thmInfo t =>
        if isDef || t.value.hasSorry then throwError "invalid actual adjunction proof {name}"
    | _ => throwError "actual adjunction body unavailable {name}"
    for ax in (← Lean.collectAxioms name) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains ax then
        throwError "nonstandard actual adjunction axiom {name}: {ax}"
    if env.isAutoDecl name || env.isProjectionFn name ||
        Lean.Linter.isDeprecated env name ||
        !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments name) then
      throwError "actual adjunction body would be skipped {name}"
    let results ← Batteries.Tactic.Lint.lintCore #[name] checks
    if results.size != 1 then throwError "actual adjunction linter result missing {name}"
    for (check, findings) in results do
      if check.name != `unusedArguments || !findings.isEmpty then
        throwError "actual adjunction unused arguments {name}: {findings.size}"
    Lean.logInfo m!"{name}: actual body/type/kind, safe, Std3, noSkip, unused0"
