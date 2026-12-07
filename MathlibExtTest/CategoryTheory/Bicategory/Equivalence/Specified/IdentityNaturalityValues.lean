/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified.IdentityNaturality
import Batteries.Tactic.Lint

/-! Audit the actual full identity-square formulas and their double inverse. -/

open CategoryTheory.Bicategory.Equivalence CategoryTheory.Bicategory.SpecifiedEquivalence

#print axioms eqToEquiv_refl_eq_id
#print axioms inverseNaturalityIso_id
#print axioms inverseNaturalityIso_id_twice
#print axioms eqSquareMate
#print axioms oppositeEqSquareMate
#print axioms eqSquareMate_refl
#print axioms oppositeEqSquareMate_refl
#print axioms oppositeEqSquareMate_eqSquareMate

run_cmd Lean.Elab.Command.liftCoreM do
  let targets := #[
    (``eqToEquiv_refl_eq_id, false),
    (``inverseNaturalityIso_id, false),
    (``inverseNaturalityIso_id_twice, false),
    (``eqSquareMate, true),
    (``oppositeEqSquareMate, true),
    (``eqSquareMate_refl, false),
    (``oppositeEqSquareMate_refl, false),
    (``oppositeEqSquareMate_eqSquareMate, false)
  ]
  let env ← Lean.getEnv
  let checks ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if checks.size != 1 then throwError "identity naturality values: selected check count"
  for (target, isDefinition) in targets do
    let info ← Lean.getConstInfo target
    if Lean.isPrivateName target || info.isUnsafe || info.isPartial || info.type.hasSorry then
      throwError "identity naturality values: invalid type {target}"
    match info with
    | .defnInfo value =>
        if !isDefinition || value.value.hasSorry then
          throwError "identity naturality values: invalid actual definition {target}"
    | .thmInfo value =>
        if isDefinition || value.value.hasSorry then
          throwError "identity naturality values: invalid actual theorem {target}"
    | _ => throwError "identity naturality values: actual body unavailable {target}"
    if env.isAutoDecl target || env.isProjectionFn target || Lean.Linter.isDeprecated env target ||
        !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments target) then
      throwError "identity naturality values: skipped {target}"
    for ax in (← Lean.collectAxioms target) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains ax then
        throwError "identity naturality values: axiom {target}: {ax}"
    let results ← Batteries.Tactic.Lint.lintCore #[target] checks
    if results.size != 1 then throwError "identity naturality values: result count {target}"
    for (check, findings) in results do
      if check.name != `unusedArguments || !findings.isEmpty then
        throwError "identity naturality values: unused argument {target}"
    Lean.logInfo
      m!"identity naturality values {target}: actual body+type/Std3/noSkip/unused0"

#lint only unusedArguments in
  MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified.IdentityNaturality
