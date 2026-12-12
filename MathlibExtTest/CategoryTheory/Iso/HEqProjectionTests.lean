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

public import MathlibExt.CategoryTheory.Iso
public import Batteries.Tactic.Lint

@[expose] public section

/-!
# Category-only heterogeneous Iso projections

The neutral owner supports arbitrary equal source/target indices and whole Iso
or hom comparisons without importing tricategories. Existing conjugation
naturality remains available from this same owner.
-/

namespace CategoryTheory.NeutralIsoTests

universe u v

variable {C : Type u} [Category.{v} C]
variable {X Y X' Y' : C} (hX : X = X') (hY : Y = Y')
variable {I : X ≅ Y} {J : X' ≅ Y'}

example (h : HEq I J) : HEq I.hom J.hom := heq_iso_hom hX hY h
example (h : HEq I J) : HEq I.inv J.inv := heq_iso_inv hX hY h
example (h : HEq I.hom J.hom) : HEq I J := heq_iso_of_hom hX hY h

end CategoryTheory.NeutralIsoTests

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[``CategoryTheory.heq_iso_hom,
    ``CategoryTheory.heq_iso_inv, ``CategoryTheory.heq_iso_of_hom,
    ``CategoryTheory.Iso.conjugate_naturality]
  for declarationName in declarations do
    let axioms ← Lean.collectAxioms declarationName
    for axiomName in axioms do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains axiomName then
        throwError "unexpected axiom {axiomName} in {declarationName}"
  let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  let results ← Batteries.Tactic.Lint.lintCore declarations linters
  for (_, findings) in results do
    if !findings.isEmpty then
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
  Lean.logInfo m!"neutral Iso public interfaces: {declarations.size} passed"
