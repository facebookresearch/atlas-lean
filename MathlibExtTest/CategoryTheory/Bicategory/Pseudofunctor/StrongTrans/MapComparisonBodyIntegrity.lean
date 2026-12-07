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

import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans.MapComparison
import Batteries.Tactic.Lint

/-! Proof-body, axiom and unused-argument checks for the three comparison equations. -/

run_cmd Lean.Elab.Command.liftCoreM do
  let rows : Array Lean.Name := #[
    `CategoryTheory.Pseudofunctor.StrongTrans.MapComparison.naturality_naturality,
    `CategoryTheory.Pseudofunctor.StrongTrans.MapComparison.naturality_id,
    `CategoryTheory.Pseudofunctor.StrongTrans.MapComparison.naturality_comp]
  let env ← Lean.getEnv
  let checks ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if checks.size != 1 then throwError "one actual unused check required"
  for name in rows do
    let info ← Lean.getConstInfo name
    if info.type.hasSorry || info.isUnsafe || info.isPartial then
      throwError "invalid type/kind {name}"
    match info with
    | .thmInfo value =>
        if value.value.hasSorry then throwError "invalid proof {name}"
    | .defnInfo value =>
        if value.value.hasSorry then throwError "invalid definition {name}"
    | _ => throwError "body unavailable {name}"
    if env.isAutoDecl name || env.isProjectionFn name || Lean.Linter.isDeprecated env name ||
        !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments name) then
      throwError "unused check would skip {name}"
    for ax in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "nonstandard axiom {name}: {ax}"
    let results ← Batteries.Tactic.Lint.lintCore #[name] checks
    if results.size != 1 then throwError "wrong linter count {name}"
    for (check, findings) in results do
      if check.name != `unusedArguments || !findings.isEmpty then
        throwError "unused arguments {name}"
    Lean.logInfo m!"{name}: actual body/type/kind, safe, Std3, noSkip, unusedArguments0"
