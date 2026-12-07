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

import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.SectionCoherence
import all MathlibExt.CategoryTheory.Tricategory.Associator.Restrictions
import Batteries.Tactic.Lint

/-!
# Module-bound audits for inverse-comparison proof helpers

The six product-section leaves remain private; associator-boundary proofs
are local to their public constructions. This test audits both owning modules
without enlarging the production API or counting local proofs as public APIs.
-/

run_cmd Lean.Elab.Command.liftCoreM do
  let moduleSpecs : Array (Lean.Name × Array String) := #[
    (`MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.SectionCoherence, #[
      "CategoryTheory.Pseudofunctor.sectL_comp_prodMap_toPrelax",
      "CategoryTheory.Pseudofunctor.sectL_comp_prodMap_mapId",
      "CategoryTheory.Pseudofunctor.sectL_comp_prodMap_mapComp",
      "CategoryTheory.Pseudofunctor.sectR_comp_unassoc_toPrelax",
      "CategoryTheory.Pseudofunctor.sectR_comp_unassoc_mapId",
      "CategoryTheory.Pseudofunctor.sectR_comp_unassoc_mapComp"]),
    (`MathlibExt.CategoryTheory.Tricategory.Associator.Restrictions, #[])]
  let env ← Lean.getEnv
  let mut declarations : Array Lean.Name := #[]
  for (moduleName, expectedSuffixes) in moduleSpecs do
    let some moduleIndex := env.getModuleIdx? moduleName
      | throwError "proof-helper module {moduleName} was not loaded"
    let candidates := env.constants.fold (init := #[]) fun names name _ =>
      if (env.getModuleIdxFor? name).any (· == moduleIndex) then names.push name else names
    for suffix in expectedSuffixes do
      let foundDecls := candidates.filter fun name => name.toString.endsWith ("." ++ suffix)
      if foundDecls.size != 1 then
        throwError "expected one private helper {suffix}, found {foundDecls.size}"
      declarations := declarations.push foundDecls[0]!
    for declarationName in candidates do
      let axioms ← Lean.collectAxioms declarationName
      for axiomName in axioms do
        if ![``propext, ``Classical.choice, ``Quot.sound].contains axiomName then
          throwError "unexpected axiom {axiomName} in {declarationName}"
  if declarations.size != 6 || declarations.toList.eraseDups.length != 6 then
    throwError "inverse-comparison private audit requires six distinct helpers"
  for declarationName in declarations do
    let info ← Lean.getConstInfo declarationName
    let axioms ← Lean.collectAxioms declarationName
    Lean.logInfo m!"{declarationName} : {info.type}"
    Lean.logInfo m!"{declarationName} axioms: {axioms}"
  let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  let results ← Batteries.Tactic.Lint.lintCore declarations linters
  for (_, findings) in results do
    if !findings.isEmpty then
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
  Lean.logInfo m!"inverse-comparison private audit: {declarations.size} passed"
