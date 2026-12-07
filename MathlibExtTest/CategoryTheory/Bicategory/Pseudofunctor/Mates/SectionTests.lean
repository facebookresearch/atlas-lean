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

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.Section
import Batteries.Tactic.Lint

/-!
# Public fixed-section adjunction clients

Independent bicategory universes and arbitrary adjunctions exercise both
section maps and read back their actual unit and counit components.
-/

namespace CategoryTheory.SectionAdjunctionPublicTests

open Bicategory Pseudofunctor

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]

example {a b : A} {f : a ⟶ b} {g : b ⟶ a} (d : f ⊣ g) (r : B) :
    (Bicategory.Prod.sectL A r).toPseudofunctor.mapAdjunction d =
      Bicategory.Adjunction.prodAdj d (Bicategory.Adjunction.id r) :=
  Pseudofunctor.mapAdjunction_sectL d r

example {a b : B} {f : a ⟶ b} {g : b ⟶ a} (l : A) (d : f ⊣ g) :
    (Bicategory.Prod.sectR l B).toPseudofunctor.mapAdjunction d =
      Bicategory.Adjunction.prodAdj (Bicategory.Adjunction.id l) d :=
  Pseudofunctor.mapAdjunction_sectR l d

example {a b : A} {f : a ⟶ b} {g : b ⟶ a} (d : f ⊣ g) (r : B) :
    ((Bicategory.Prod.sectL A r).toPseudofunctor.mapAdjunction d).unit =
      (d.unit, (ρ_ (𝟙 r)).inv) := by
  rw [Pseudofunctor.mapAdjunction_sectL]
  rfl

example {a b : B} {f : a ⟶ b} {g : b ⟶ a} (l : A) (d : f ⊣ g) :
    ((Bicategory.Prod.sectR l B).toPseudofunctor.mapAdjunction d).counit =
      ((ρ_ (𝟙 l)).hom, d.counit) := by
  rw [Pseudofunctor.mapAdjunction_sectR]
  rfl

#print axioms CategoryTheory.Pseudofunctor.mapAdjunction_sectL
#print axioms CategoryTheory.Pseudofunctor.mapAdjunction_sectR

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[``CategoryTheory.Pseudofunctor.mapAdjunction_sectL,
    ``CategoryTheory.Pseudofunctor.mapAdjunction_sectR]
  if declarations.size != 2 || declarations.toList.eraseDups.length != 2 then
    throwError "section public audit requires two canonical declarations"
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
  Lean.logInfo m!"section public audit: declarations={declarations.size}"

end CategoryTheory.SectionAdjunctionPublicTests
