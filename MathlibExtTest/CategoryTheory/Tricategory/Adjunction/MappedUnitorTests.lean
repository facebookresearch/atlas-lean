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

import MathlibExt.CategoryTheory.Tricategory.Adjunction.MappedUnitor
import Batteries.Tactic.Lint

/-!
# Public mapped inverse-right-unitor adjunction clients

The original-pair consumer and both selected cap readbacks use the canonical
native theorem with three arbitrary objects and four independent levels.
-/

namespace CategoryTheory.MappedUnitorPublicTests

open Bicategory Pseudofunctor TricategoryStruct TricategoryData
open scoped Pseudofunctor.StrongTrans

universe xN wN vN uN
variable {T : Type uN} [instT : TricategoryData.{xN, wN, vN, uN} T]
variable {a b c : T}

-- Read back the actual chosen native unit, not only the forward adjoint arrow.
example (v : a ⟶ b) (u : b ⟶ c) :
    (((TricategoryStruct.postComp a u).mapEquivalenceViaAdjunction
      (TricategoryData.rUnitEquiv v)).symm'.toAdjunction).unit =
        (TricategoryStruct.adjWhiskerRight (TricategoryData.adjRUnitInv v) u).unit :=
  congrArg
    (fun d : (TricategoryData.rUnit₂Inv v ▷ₜ u) ⊣ (TricategoryData.rUnit₂ v ▷ₜ u) =>
      d.unit)
    (postComp_rUnitEquiv_symm'_toAdjunction v u)

-- Read back the actual counit of those same fixed native adjoint arrows.
example (v : a ⟶ b) (u : b ⟶ c) :
    (((TricategoryStruct.postComp a u).mapEquivalenceViaAdjunction
      (TricategoryData.rUnitEquiv v)).symm'.toAdjunction).counit =
        (TricategoryStruct.adjWhiskerRight (TricategoryData.adjRUnitInv v) u).counit :=
  congrArg
    (fun d : (TricategoryData.rUnit₂Inv v ▷ₜ u) ⊣ (TricategoryData.rUnit₂ v ▷ₜ u) =>
      d.counit)
    (postComp_rUnitEquiv_symm'_toAdjunction v u)

-- The original-pair target prefix uses this complete adjunction value.
example {A X : T} (u : A ⟶ X) (v : X ⟶ A) :
    ((TricategoryStruct.postComp X u).mapEquivalenceViaAdjunction
      (TricategoryData.rUnitEquiv v)).symm'.toAdjunction =
        TricategoryStruct.adjWhiskerRight (TricategoryData.adjRUnitInv v) u :=
  postComp_rUnitEquiv_symm'_toAdjunction v u


#print axioms CategoryTheory.TricategoryData.postComp_rUnitEquiv_symm'_toAdjunction

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[``CategoryTheory.TricategoryData.postComp_rUnitEquiv_symm'_toAdjunction]
  if declarations.size != 1 || declarations.toList.eraseDups.length != 1 then
    throwError "mapped unitor public audit requires its actual canonical theorem"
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
  Lean.logInfo m!"mapped unitor public audit: declarations={declarations.size}"

end CategoryTheory.MappedUnitorPublicTests
