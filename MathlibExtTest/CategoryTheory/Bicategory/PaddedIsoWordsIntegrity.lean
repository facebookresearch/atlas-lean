/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Bicategory.PaddedIsoWordTactics
import MathlibExt.CategoryTheory.Bicategory.PaddedIsoChainTactics
import Batteries.Tactic.Lint.Frontend
import Batteries.Tactic.Lint.Misc
import Lean.Util.CollectAxioms

/-!
# Actual integrity of selected complete word and exact-chain builders

The body checks select eight word helpers, six chain helpers and three named
entries. The accepted padded mathematical APIs are not re-audited here.
Both changed modules receive their actual complete unused-argument checks.
-/

run_cmd do
  let stdout ← IO.getStdout
  stdout.putStrLn "padded builder imports ready"
  stdout.flush

run_cmd Lean.Elab.Command.liftTermElabM do
  let stdout ← IO.getStdout
  let specs := #[
    (`MathlibExt.CategoryTheory.Bicategory.PaddedIsoWordTactics,
      `CategoryTheory.BicategoricalIsoWordTactics,
      #["isoView", "exprArg", "syntaxApp", "coherenceProof", "equalityIso", "wordApp",
        "wordProof", "closePaddedIsoWord"], #["paddedIsoWord"]),
    (`MathlibExt.CategoryTheory.Bicategory.PaddedIsoChainTactics,
      `CategoryTheory.BicategoricalIsoChainTactics,
      #["isoView", "exprArg", "syntaxApp", "coherenceProof", "closeExactIsoWordSandwich",
        "closeExactIsoConnector"], #["exactIsoWordSandwich", "exactIsoConnector"])]
  let env ← Lean.getEnv
  let checks ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if checks.size != 1 then throwError "one actual builder unused check required"
  let actualCheck ← match checks[0]? with
    | some check => pure check
    | none => throwError "the actual builder unused check is absent"
  if actualCheck.name != `unusedArguments then throwError "actual builder linter identity"
  for (moduleName, userPrefix, privateNames, entryNames) in specs do
    let decls := (← Batteries.Tactic.Lint.getDeclsInPackage moduleName).filter fun name =>
      match env.const2ModIdx[name]? with
      | some index => env.header.moduleNames[index]! == moduleName
      | none => false
    if decls.isEmpty then throwError "actual imported builder module is empty {moduleName}"
    let mut selected : Array Lean.Name := #[]
    for suffix in privateNames do
      let userName := Lean.Name.str userPrefix suffix
      let selectedMatches := decls.filter fun name =>
        Lean.privateToUserName? name == some userName
      if selectedMatches.size != 1 then
        throwError "one actual selected builder body for {userName}: {selectedMatches.size}"
      selected := selected.push selectedMatches[0]!
    for suffix in entryNames do selected := selected.push (Lean.Name.str userPrefix suffix)
    for name in selected do
      stdout.putStrLn s!"padded builder body start: {name}"
      stdout.flush
      let info ← Lean.getConstInfo name
      if info.type.hasSorry || info.isUnsafe || info.isPartial then
        throwError "invalid actual builder type/kind {name}"
      match info with
      | .defnInfo value =>
          if value.value.hasSorry then throwError "invalid actual builder construction {name}"
      | _ => throwError "actual selected builder body unavailable {name}"
      if env.isAutoDecl name || env.isProjectionFn name || Lean.Linter.isDeprecated env name ||
          !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments name) then
        throwError "actual builder unused check would skip {name}"
      stdout.putStrLn s!"padded builder axioms start: {name}"
      stdout.flush
      for ax in (← Lean.collectAxioms name) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "nonstandard actual builder axiom {name}: {ax}"
      stdout.putStrLn s!"padded builder unusedArguments start: {name}"
      stdout.flush
      if let some finding ← actualCheck.test name then
        throwError "actual builder unused arguments {name}: {finding}"
      Lean.logInfo m!"{name}: actual body/type/kind, safe, Std3, noSkip, unusedArguments0"
    for name in decls do
      if let some finding ← actualCheck.test name then
        throwError "actual builder module unused arguments {name}: {finding}"
    Lean.logInfo m!"{moduleName}: actual module unusedArguments0 ({decls.size} declarations)"

-- The combined entrypoint keeps actual rejection behavior for each public tactic.
example : True := by
  fail_if_success padded_iso_word
  trivial

example : True := by
  fail_if_success exact_iso_word_sandwich missingBefore missingMiddle missingAfter
  trivial

example : True := by
  fail_if_success exact_iso_connector missingFirst missingSecond
  trivial
