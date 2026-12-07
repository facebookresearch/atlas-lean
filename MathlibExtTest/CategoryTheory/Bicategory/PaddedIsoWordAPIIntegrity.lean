/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Bicategory.PaddedIsoConnectors
import Batteries.Tactic.Lint

/-! # Actual integrity of all seventeen complete padded-word mathematical APIs -/

run_cmd do
  let stdout ← IO.getStdout
  stdout.putStrLn "padded API imports ready"
  stdout.flush

run_cmd Lean.Elab.Command.liftTermElabM do
  let stdout ← IO.getStdout
  let moduleNames := #[`MathlibExt.CategoryTheory.Bicategory.PaddedIsoWords,
    `MathlibExt.CategoryTheory.Bicategory.PaddedIsoConnectors]
  let names := (#[
    "isTransportedIsoWord_padded", "isTransportedIsoWord_sandwich",
    "isTransportedIsoWord_bicategoricalIsoComp", "isEqualityTransport_bicategoricalIsoComp",
    "isTransportedIsoWord_bicategoricalSandwich", "isEqualityTransport_coherenceRefl",
    "isEqualityTransport_coherenceWhiskerLeft", "isEqualityTransport_coherenceWhiskerRight",
    "isEqualityTransport_coherenceTensorRight", "isEqualityTransport_coherenceTensorRight'",
    "isEqualityTransport_coherenceLeft", "isEqualityTransport_coherenceLeft'",
    "isEqualityTransport_coherenceRight", "isEqualityTransport_coherenceRight'",
    "isEqualityTransport_coherenceAssoc", "isEqualityTransport_coherenceAssoc'",
    "isEqualityTransport_bicategoricalConnector"].map
    fun suffix => Lean.Name.str `CategoryTheory suffix)
  let env ← Lean.getEnv
  let checks ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if checks.size != 1 then throwError "one actual padded API unused check required"
  let actualCheck ← match checks[0]? with
    | some check => pure check
    | none => throwError "the actual padded API unused check is absent"
  for name in names do
    stdout.putStrLn s!"padded API body start: {name}"
    stdout.flush
    let info ← Lean.getConstInfo name
    if info.type.hasSorry || info.isUnsafe || info.isPartial || Lean.isPrivateName name then
      throwError "invalid actual padded API type/kind {name}"
    match info with
    | .thmInfo value =>
        if value.value.hasSorry then throwError "invalid actual padded API proof {name}"
    | .defnInfo value =>
        if value.value.hasSorry then throwError "invalid actual padded API construction {name}"
    | _ => throwError "actual padded API body unavailable {name}"
    if env.isAutoDecl name || env.isProjectionFn name || Lean.Linter.isDeprecated env name ||
        !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments name) then
      throwError "actual padded API unused check would skip {name}"
    stdout.putStrLn s!"padded API axioms start: {name}"
    stdout.flush
    for ax in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "nonstandard actual padded API axiom {name}: {ax}"
    if actualCheck.name != `unusedArguments then
      throwError "actual padded API linter identity {name}"
    stdout.putStrLn s!"padded API unusedArguments start: {name}"
    stdout.flush
    if let some finding ← actualCheck.test name then
      throwError "actual padded API unused arguments {name}: {finding}"
    Lean.logInfo m!"{name}: actual body/type/kind, safe, Std3, noSkip, unusedArguments0"
  for moduleName in moduleNames do
    let decls := (← Batteries.Tactic.Lint.getDeclsInPackage moduleName).filter fun name =>
      match env.const2ModIdx[name]? with
      | some index => env.header.moduleNames[index]! == moduleName
      | none => false
    if decls.isEmpty then throwError "actual imported padded API module is empty {moduleName}"
    for decl in decls do
      stdout.putStrLn s!"padded API module unusedArguments start: {decl}"
      stdout.flush
      if actualCheck.name != `unusedArguments then
        throwError "actual padded API module linter identity"
      if let some finding ← actualCheck.test decl then
        throwError "actual padded API module unused check failed {decl}: {finding}"
    Lean.logInfo m!"{moduleName}: actual module unusedArguments0 ({decls.size} declarations)"
