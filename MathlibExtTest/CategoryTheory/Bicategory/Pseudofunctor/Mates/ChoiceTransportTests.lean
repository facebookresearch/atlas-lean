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

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.ChoiceTransport
import Batteries.Tactic.Lint

/-!
# Public chosen-equivalence transport clients

Mapping and evaluation retain complete symmetric equivalence and adjunction
values. Generic source and target bicategory universe levels are independent.
-/

namespace CategoryTheory.MappedChoicesPublicTests

open Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]

example (F : A ⥤ᵖ B) {a b : A} (e : a ≌ b) :
    (F.mapEquivalenceViaAdjunction e).toAdjunction =
      F.mapAdjunction e.toAdjunction :=
  Pseudofunctor.mapEquivalenceViaAdjunction_toAdjunction F e

example (F : A ⥤ᵖ B) {a b : A} (e : a ≌ b) :
    F.mapEquivalenceViaAdjunction e.symm' =
      (F.mapEquivalenceViaAdjunction e).symm' :=
  Pseudofunctor.mapEquivalenceViaAdjunction_symm' F e

example {P Q : A ⥤ᵖ B} (e : P ≌ Q) (a : A) :
    Bicategory.Equivalence.appEquiv e.symm' a =
      (Bicategory.Equivalence.appEquiv e a).symm' :=
  Bicategory.Equivalence.appEquiv_symm' e a

example (F : A ⥤ᵖ B) {a b : A} (e : a ≌ b) :
    (F.mapEquivalenceViaAdjunction e.symm').unit =
      (F.mapEquivalenceViaAdjunction e).counit.symm := by
  apply Iso.ext
  change (F.mapId b).inv ≫ (F.map₂ e.counit.inv ≫ (F.mapComp e.inv e.hom).hom) =
    ((F.mapId b).inv ≫ F.map₂ e.counit.inv) ≫ (F.mapComp e.inv e.hom).hom
  exact (Category.assoc _ _ _).symm

example {P Q : A ⥤ᵖ B} (e : P ≌ Q) (a : A) :
    (Bicategory.Equivalence.appEquiv e.symm' a).counit =
      (Bicategory.Equivalence.appEquiv e a).unit.symm := by
  apply Iso.ext
  rfl

#print axioms CategoryTheory.Pseudofunctor.mapEquivalenceViaAdjunction_toAdjunction
#print axioms CategoryTheory.Pseudofunctor.mapEquivalenceViaAdjunction_symm'
#print axioms CategoryTheory.Bicategory.Equivalence.appEquiv_symm'

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[``CategoryTheory.Pseudofunctor.mapEquivalenceViaAdjunction_toAdjunction,
    ``CategoryTheory.Pseudofunctor.mapEquivalenceViaAdjunction_symm',
    ``CategoryTheory.Bicategory.Equivalence.appEquiv_symm']
  if declarations.size != 3 || declarations.toList.eraseDups.length != 3 then
    throwError "chosen transport public audit requires all three canonical names"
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
  Lean.logInfo m!"chosen transport public audit: declarations={declarations.size}"

end CategoryTheory.MappedChoicesPublicTests
