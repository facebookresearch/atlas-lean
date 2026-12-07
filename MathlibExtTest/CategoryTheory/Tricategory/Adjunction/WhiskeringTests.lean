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

import MathlibExt.CategoryTheory.Tricategory.Adjunction.Whiskering
import Batteries.Tactic.Lint

/-!
# Public native adjunction-whiskering clients

Both mappings retain the complete native adjunction; readbacks exercise
chosen unit and counit data at four independent tricategory levels.
-/

namespace CategoryTheory.AdjunctionWhiskeringPublicTests

open Bicategory Pseudofunctor TricategoryStruct
open scoped Pseudofunctor.StrongTrans

universe x w v u

variable {T : Type u} [instT : TricategoryStruct.{x, w, v, u} T]
variable {a b c : T}

example {P Q : a ⟶ b} {p : P ⟶ Q} {q : Q ⟶ P} (d : p ⊣ q) (h : b ⟶ c) :
    (TricategoryStruct.postComp a h).mapAdjunction d = adjWhiskerRight d h :=
  postComp_mapAdjunction d h

example (h : a ⟶ b) {P Q : b ⟶ c} {p : P ⟶ Q} {q : Q ⟶ P} (d : p ⊣ q) :
    (TricategoryStruct.preComp h c).mapAdjunction d = adjWhiskerLeft h d :=
  preComp_mapAdjunction h d

example {P Q : a ⟶ b} {p : P ⟶ Q} {q : Q ⟶ P} (d : p ⊣ q) (h : b ⟶ c) :
    ((TricategoryStruct.postComp a h).mapAdjunction d).unit =
      (adjWhiskerRight d h).unit :=
  congrArg Bicategory.Adjunction.unit (postComp_mapAdjunction d h)

example (h : a ⟶ b) {P Q : b ⟶ c} {p : P ⟶ Q} {q : Q ⟶ P} (d : p ⊣ q) :
    ((TricategoryStruct.preComp h c).mapAdjunction d).counit =
      (adjWhiskerLeft h d).counit :=
  congrArg Bicategory.Adjunction.counit (preComp_mapAdjunction h d)

#print axioms CategoryTheory.TricategoryStruct.postComp_mapAdjunction
#print axioms CategoryTheory.TricategoryStruct.preComp_mapAdjunction

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[``CategoryTheory.TricategoryStruct.postComp_mapAdjunction,
    ``CategoryTheory.TricategoryStruct.preComp_mapAdjunction]
  if declarations.size != 2 || declarations.toList.eraseDups.length != 2 then
    throwError "native whiskering public audit requires two canonical declarations"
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
  Lean.logInfo m!"native whiskering public audit: declarations={declarations.size}"

end CategoryTheory.AdjunctionWhiskeringPublicTests
