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

import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.CompositorTriplePasting
import all MathlibExt.CategoryTheory.Iso.ThreeComparisons
import all MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.PseudofunctorAssociativityTransport
import all MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.ComparisonComposition
import Batteries.Tactic.Lint

/-!
# Actual prescribed middle-comparison and composition proofs

The two proofs retain all original complete comparison Isos and their
three comparison equalities; no independent interchange law is assumed.
-/

run_cmd Lean.Elab.Command.liftCoreM do
  let targets := #[
    ``CategoryTheory.Pseudofunctor.adjustedTripleComparison_eq,
    ``CategoryTheory.Iso.threeComparisons_comp ]
  let checks ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if checks.size != 1 then throwError "cubical supplement checker count"
  let env ← Lean.getEnv
  if env.contains `CategoryTheory.Gray.threeComparisons_comp then
    throwError "obsolete Gray three-comparison alias remains"
  for target in targets do
    let info ← Lean.getConstInfo target
    if info.isUnsafe || info.isPartial || info.type.hasSorry then
      throwError "cubical supplement invalid type {target}"
    match info with
    | .thmInfo value =>
        if value.value.hasSorry then throwError "cubical supplement proof sorry {target}"
    | _ => throwError "cubical supplement actual proof unavailable {target}"
    for ax in (← Lean.collectAxioms target) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains ax then
        throwError "cubical supplement nonstandard axiom {target}: {ax}"
    if Lean.isPrivateName target || env.isAutoDecl target || env.isProjectionFn target ||
        Lean.Linter.isDeprecated env target ||
        !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments target) then
      throwError "cubical supplement skipped target {target}"
    let results ← Batteries.Tactic.Lint.lintCore #[target] checks
    if results.size != 1 then throwError "cubical supplement result count {target}"
    for (check, findings) in results do
      if check.name != `unusedArguments || !findings.isEmpty then
        throwError "cubical supplement unused argument {target}"
    Lean.logInfo m!"cubical supplement {target}: actual proof/type/Std3/noSkip/unused0"
