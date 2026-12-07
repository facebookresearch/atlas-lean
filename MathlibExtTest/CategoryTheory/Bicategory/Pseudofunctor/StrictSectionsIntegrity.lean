/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.StrictSections
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.StrictSections
public import MathlibExtTest.CategoryTheory.Bicategory.Pseudofunctor.StrictSections
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Inclusions
import all MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Inclusions
import Batteries.Tactic.Lint

/-!
Actual native strict section bodies and original facade,
with direct independent-universe clients.
-/

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let entries : Array (Lean.Name × Array Lean.Name) := #[
    (`MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.StrictSections,
      #[`CategoryTheory.Bicategory.Prod.sectL_map_comp,
        `CategoryTheory.Bicategory.Prod.sectL_mapComp_eq,
        `CategoryTheory.Bicategory.Prod.sectLStrict,
        `CategoryTheory.Bicategory.Prod.sectR_map_comp,
        `CategoryTheory.Bicategory.Prod.sectR_mapComp_eq,
        `CategoryTheory.Bicategory.Prod.sectRStrict])]
  let checks ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if checks.size != 1 then throwError "Unused-argument check unavailable"
  for (owner, names) in entries do
    let some idx := env.getModuleIdx? owner | throwError "Missing passing owner {owner}"
    let bodies := env.constants.toList.filter (fun (name, _) =>
      env.getModuleIdxFor? name == some idx)
    for user in names do
      let some (name, info) := bodies.find? (fun (name, _) =>
        Lean.privateToUserName name == user) |
        throwError "Missing actual body {user} in {owner}"
      if info.type.hasSorry || info.isUnsafe || info.isPartial then
        throwError "Invalid actual type or safety {name}"
      match info with
      | .defnInfo d => if d.value.hasSorry then throwError "Sorry in value {name}"
      | .thmInfo t => if t.value.hasSorry then throwError "Sorry in proof {name}"
      | _ => throwError "Actual body unavailable {name}"
      for ax in (← Lean.collectAxioms name) do
        if ![``propext, ``Classical.choice, ``Quot.sound].contains ax then
          throwError "Nonstandard axiom {name}: {ax}"
      if Lean.Linter.isDeprecated env name ||
          !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments name) then
        throwError "Unused-argument check would skip {name}"
      let results ← Batteries.Tactic.Lint.lintCore #[name] checks
      if results.size != 1 then throwError "Missing unused-argument result {name}"
      for (check, findings) in results do
        if check.name != `unusedArguments || !findings.isEmpty then
          throwError "Unused arguments {name}: {findings.size}"
    Lean.logInfo m!"{owner}: {names.size} actual original bodies/types safe, Std3, noSkip, unused0"
  let some facadeIdx := env.getModuleIdx?
      `MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Inclusions |
    throwError "Missing original Inclusions facade"
  let facadeBodies := env.constants.toList.filter (fun (name, _) =>
    env.getModuleIdxFor? name == some facadeIdx)
  if !facadeBodies.isEmpty then
    throwError "Original Inclusions facade still owns {facadeBodies.length} declarations"
  Lean.logInfo "Original Inclusions facade: zero declarations; neutral provider is the sole owner"
