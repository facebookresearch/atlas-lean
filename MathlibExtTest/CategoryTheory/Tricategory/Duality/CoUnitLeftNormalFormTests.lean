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

import MathlibExt.CategoryTheory.Tricategory.Duality.Co.UnitLeftNormalForm
import Batteries.Tactic.Lint

/-!
# Public stored unit-left normal-form contract

The full client retains four independent tricategory universe levels, every
original face and each of the five stored structural joins. The Basic mirror
readback remains definitionally equal.
-/

namespace CategoryTheory

open Bicategory TricategoryStruct TricategoryData TricategoryCells
open scoped Pseudofunctor.StrongTrans

universe xFresh wFresh vFresh uFresh

example
    {B : Type uFresh} [TricategoryCells.{xFresh, wFresh, vFresh, uFresh} B]
    {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    let p := (rUnit₂Inv f ▷ₜ g) ▷ₜ h
    let q := α_ₜ f (𝟙 b) g ▷ₜ h
    let r := (f ◁ₜ lUnit₂ g) ▷ₜ h
    let alpha := α_ₜ f g h
    let uu := α_ₜ f (𝟙 b ≫ g) h
    let ell := f ◁ₜ (lUnit₂ g ▷ₜ h)
    let vv := f ◁ₜ α_ₜ (𝟙 b) g h
    let ww := f ◁ₜ lUnit₂ (g ≫ h)
    let xi := α_ₜ (f ≫ 𝟙 b) g h
    let zeta := α_ₜ f (𝟙 b) (g ≫ h)
    let tau := rUnit₂Inv f ▷ₜ (g ≫ h)
    let F1 := whiskerLeftIso (p ≫ q) (assocNatM f (lUnit₂ g) h)
    let F2 := whiskerLeftIso (p ≫ q ≫ uu) (leftUnitorCompWhiskerLeft f g h)
    let F3 := whiskerLeftIso p (whiskerRightIso (pentagonator f (𝟙 b) g h) ww)
    let F4 := whiskerRightIso (assocNatL (rUnit₂Inv f) g h) (zeta ≫ ww)
    let terminal := TriDual.Co.unit₂LeftTerminalIso' f g h
    let D0 := (α_ p q (r ≫ alpha)).symm
    let D1 := α_ p q (uu ≫ ell) ≪≫
      whiskerLeftIso p (α_ q uu ell).symm ≪≫ (α_ p (q ≫ uu) ell).symm
    let D2 := α_ p (q ≫ uu) (vv ≫ ww) ≪≫
      whiskerLeftIso p
        (α_ q uu (vv ≫ ww) ≪≫
          whiskerLeftIso q (α_ uu vv ww).symm ≪≫ (α_ q (uu ≫ vv) ww).symm)
    let D3 := whiskerLeftIso p (α_ xi zeta ww) ≪≫ (α_ p xi (zeta ≫ ww)).symm
    let D4 := α_ alpha tau (zeta ≫ ww)
    TriDual.Co.unit₂LeftIso' f g h =
      Iso.refl (unit₂Src f g h) ≪≫ D0 ≪≫ F1 ≪≫ D1 ≪≫ F2 ≪≫ D2 ≪≫
        F3 ≪≫ D3 ≪≫ F4 ≪≫ D4 ≪≫ terminal :=
  TriDual.Co.unit₂LeftIso'_eq f g h

/-- The original Basic value has not been changed by the readback. -/
example {B : Type uFresh} [TricategoryCells.{xFresh, wFresh, vFresh, uFresh} B]
    {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (TriDual.Co.unit₂LeftIso' f g h).hom = unit₂Left f g h := rfl


example
    {B : Type uFresh} [TricategoryCells.{xFresh, wFresh, vFresh, uFresh} B]
    {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    let p := (rUnit₂Inv f ▷ₜ g) ▷ₜ h
    let q := α_ₜ f (𝟙 b) g ▷ₜ h
    let r := (f ◁ₜ lUnit₂ g) ▷ₜ h
    let alpha := α_ₜ f g h
    let atom := unitorWhiskerRight f g h
    let Pack := whiskerLeftIso p (α_ q r alpha).symm ≪≫
      (α_ p (q ≫ r) alpha).symm
    TriDual.Co.unit₂RightIso' f g h =
      Pack ≪≫ whiskerRightIso atom alpha ≪≫ λ_ alpha :=
  TriDual.Co.unit₂RightIso'_eq f g h

/-- The original Basic mirror remains definitionally equal. -/
example {B : Type uFresh} [TricategoryCells.{xFresh, wFresh, vFresh, uFresh} B]
    {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (TriDual.Co.unit₂RightIso' f g h).hom = unit₂Right f g h := rfl


end CategoryTheory

-- The owner build checks the proof. Imported opaque bodies are not inspected here;
-- this checks the public interface, permitted axioms and lint invocation.
run_cmd Lean.Elab.Command.liftCoreM do
  let targets := #[``CategoryTheory.TriDual.Co.unit₂LeftIso'_eq,
    ``CategoryTheory.TriDual.Co.unit₂RightIso'_eq]
  if targets.size != 2 || targets.toList.eraseDups.length != 2 then
    throwError "normal-form diagnostic requires two distinct interfaces"
  let env ← Lean.getEnv
  for target in targets do
    let info ← Lean.getConstInfo target
    if Lean.isPrivateName target || info.isUnsafe || info.isPartial ||
        info.type.hasSorry then
      throwError "invalid public actual stored unit-left normal form producer"
    if env.isAutoDecl target || env.isProjectionFn target ||
        Lean.Linter.isDeprecated env target then
      throwError "unusedArguments would skip the actual stored unit-left normal form producer"
    if !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments target) then
      throwError "actual stored unit-left normal form producer has unusedArguments suppression"
    for axiomName in (← Lean.collectAxioms target) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains axiomName then
        throwError "unexpected actual stored unit-left normal form axiom {axiomName}"
  let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if linters.size != 1 then throwError "normal-form linter is not singular"
  for linter in linters do
    if linter.name != `unusedArguments then throwError "incorrect normal-form linter"
  let results ← Batteries.Tactic.Lint.lintCore targets linters
  if results.size != 1 then throwError "normal-form lint result is not singular"
  for (_, findings) in results do
    if !findings.isEmpty then
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
  Lean.logInfo m!"stored unit-left normal form: public interface and full client checked"
