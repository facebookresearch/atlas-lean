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

import all MathlibExt.CategoryTheory.Bicategory.Pasting.CompositorUnit
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.CopyHom.Comparison
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans.MapComparison
import Batteries.Tactic.Lint

/-!
# Existing copied hom comparison and cap criterion integrity

Read the original public copied hom API at its original type and evaluate
actual promoted and criterion proof bodies.
-/

run_cmd Lean.Elab.Command.liftCoreM do
  let rows : Array Lean.Name := #[
    `CategoryTheory.Pseudofunctor.copyHom_compositor_unit_word,
    `CategoryTheory.Pseudofunctor.copyHomStrongTrans,
    `CategoryTheory.Pseudofunctor.copyHomStrongTrans_app,
    `CategoryTheory.Pseudofunctor.copyHomStrongTrans_naturality,
    `CategoryTheory.Pseudofunctor.copyHomEquivalence,
    `CategoryTheory.Pseudofunctor.copyHomEquivalence_hom,
    `CategoryTheory.Pseudofunctor.copyHomEquivalence_hom_app,
    `CategoryTheory.Pseudofunctor.copyHomEquivalence_inv_app,
    `CategoryTheory.Pseudofunctor.StrongTrans.MapComparison.naturality_naturality,
    `CategoryTheory.Pseudofunctor.StrongTrans.MapComparison.naturality_id,
    `CategoryTheory.Pseudofunctor.StrongTrans.MapComparison.naturality_comp]
  let env ← Lean.getEnv
  let checks ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if checks.size != 1 then throwError "one actual unused check required"
  for name in rows do
    let info ← Lean.getConstInfo name
    if info.type.hasSorry || info.isUnsafe || info.isPartial then
      throwError "invalid type/kind {name}"
    match info with
    | .thmInfo value =>
        if value.value.hasSorry then throwError "invalid proof {name}"
    | .defnInfo value =>
        if value.value.hasSorry then throwError "invalid definition {name}"
    | _ => throwError "body unavailable {name}"
    if env.isAutoDecl name || env.isProjectionFn name || Lean.Linter.isDeprecated env name ||
        !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments name) then
      throwError "unused check would skip {name}"
    for ax in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "nonstandard axiom {name}: {ax}"
    let results ← Batteries.Tactic.Lint.lintCore #[name] checks
    if results.size != 1 then throwError "wrong linter count {name}"
    for (check, findings) in results do
      if check.name != `unusedArguments || !findings.isEmpty then
        throwError "unused arguments {name}"
    Lean.logInfo m!"{name}: actual body/type/kind, safe, Std3, noSkip, unusedArguments0"

noncomputable section

namespace CategoryTheory.Pseudofunctor

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  (F : A ⥤ᵖ B)
  (m : ∀ {a b : A}, (a ⟶ b) → (F.obj a ⟶ F.obj b))
  (phi : ∀ {a b : A} (f : a ⟶ b), m f ≅ F.map f)

example : StrongTrans F (copyHom F m phi) := copyHomStrongTrans F m phi

example (a : A) : (copyHomStrongTrans F m phi).app a = 𝟙 (F.obj a) :=
  copyHomStrongTrans_app F m phi a

example {a b : A} (f : a ⟶ b) :
    (copyHomStrongTrans F m phi).naturality f =
      ρ_ (F.map f) ≪≫ (phi f).symm ≪≫ (λ_ (m f)).symm :=
  copyHomStrongTrans_naturality F m phi f

example : Bicategory.Equivalence F (copyHom F m phi) := copyHomEquivalence F m phi

example : (copyHomEquivalence F m phi).hom = copyHomStrongTrans F m phi :=
  copyHomEquivalence_hom F m phi

example (a : A) : (copyHomEquivalence F m phi).inv.app a = 𝟙 (F.obj a) :=
  copyHomEquivalence_inv_app F m phi a

end CategoryTheory.Pseudofunctor
