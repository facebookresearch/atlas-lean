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

public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified.Mate.Unbend
import all MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified.Mate.Unbend
import Batteries.Tactic.Lint

/-!
# Integrity of the four chosen bend and unbend cancellations
-/

@[expose] public section

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let targets := #[
    (``CategoryTheory.Bicategory.Equivalence.unbendL_bendL, false),
    (``CategoryTheory.Bicategory.Equivalence.unbendR_bendR, false),
    (``CategoryTheory.Bicategory.Equivalence.bendL_unbendL, false),
    (``CategoryTheory.Bicategory.Equivalence.bendR_unbendR, false)
  ]
  if targets.size != 4 then throwError "V16 all four original bend/unbend targets"
  let checks ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if checks.size != 1 then throwError "V16 unbend selected lint count"
  for (target, isDefinition) in targets do
    let info ← Lean.getConstInfo target
    if Lean.isPrivateName target || info.isUnsafe || info.isPartial || info.type.hasSorry then
      throwError "V16 unbend invalid type {target}"
    match info with
    | .defnInfo value =>
        if !isDefinition || value.value.hasSorry then
          throwError "V16 unbend invalid definition {target}"
    | .thmInfo value =>
        if isDefinition || value.value.hasSorry then
          throwError "V16 unbend invalid theorem {target}"
    | _ => throwError "V16 unbend actual body unavailable {target}"
    if env.isAutoDecl target || env.isProjectionFn target ||
        Lean.Linter.isDeprecated env target ||
        !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments target) then
      throwError "V16 unbend skipped actual body {target}"
    for ax in (← Lean.collectAxioms target) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains ax then
        throwError "V16 unbend axiom {target}: {ax}"
    let results ← Batteries.Tactic.Lint.lintCore #[target] checks
    if results.size != 1 then throwError "V16 unbend returned lint count {target}"
    for (check, findings) in results do
      if check.name != `unusedArguments || !findings.isEmpty then
        throwError "V16 unbend unused arguments {target}"
    Lean.logInfo m!"V16 unbend {target}: body/type/Std3/noSkip/unused0"
