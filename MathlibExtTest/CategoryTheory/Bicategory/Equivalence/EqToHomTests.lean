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

import MathlibExt.CategoryTheory.Bicategory.Equivalence.EqToHom
import Batteries.Tactic.Lint

/-!
# Consumers of equality-induced bicategorical equivalences

The equality-induced equivalence supplies a genuine native adjunction and
retains both equality-oriented cells and its selected unit/corrected counit.
-/

namespace CategoryTheory

open Bicategory

universe w v u

variable {C : Type u} [Bicategory.{w, v} C]

example {x y : C} (h : x = y) :
    Bicategory.Adjunction (Bicategory.Equivalence.eqToEquiv h).hom
      (Bicategory.Equivalence.eqToEquiv h).inv :=
  (Bicategory.Equivalence.eqToEquiv h).adj

example {x y : C} (h : x = y) :
    (Bicategory.Equivalence.eqToEquiv h).hom = eqToHom h :=
  Bicategory.Equivalence.eqToEquiv_hom h

example {x y : C} (h : x = y) :
    (Bicategory.Equivalence.eqToEquiv h).inv = eqToHom h.symm :=
  Bicategory.Equivalence.eqToEquiv_inv h

example {x y : C} (h : x = y) :
    HEq (Bicategory.Equivalence.eqToEquiv h).unit (ρ_ (𝟙 x)).symm :=
  Bicategory.Equivalence.eqToEquiv_unit_heq h

example {x y : C} (h : x = y) :
    HEq (Bicategory.Equivalence.eqToEquiv h).counit
      (Bicategory.adjointifyCounit (ρ_ (𝟙 x)).symm (ρ_ (𝟙 x))) :=
  Bicategory.Equivalence.eqToEquiv_counit_heq h

#check @Bicategory.Equivalence.eqToEquiv
#check @Bicategory.Equivalence.eqToEquiv_hom
#check @Bicategory.Equivalence.eqToEquiv_inv
#check @Bicategory.Equivalence.eqToEquiv_unit_heq
#check @Bicategory.Equivalence.eqToEquiv_counit_heq

#print axioms Bicategory.Equivalence.eqToEquiv
#print axioms Bicategory.Equivalence.eqToEquiv_hom
#print axioms Bicategory.Equivalence.eqToEquiv_inv
#print axioms Bicategory.Equivalence.eqToEquiv_unit_heq
#print axioms Bicategory.Equivalence.eqToEquiv_counit_heq

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[``Bicategory.Equivalence.eqToEquiv,
    ``Bicategory.Equivalence.eqToEquiv_hom,
    ``Bicategory.Equivalence.eqToEquiv_inv,
    ``Bicategory.Equivalence.eqToEquiv_unit_heq,
    ``Bicategory.Equivalence.eqToEquiv_counit_heq]
  if declarations.size != 5 || declarations.toList.eraseDups.length != 5 then
    throwError "eqToEquiv consumer audit requires five distinct names"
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
  Lean.logInfo m!"eqToEquiv canonical consumer audit: names={declarations.size}"

end CategoryTheory
