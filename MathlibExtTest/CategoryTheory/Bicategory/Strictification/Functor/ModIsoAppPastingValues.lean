/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoAppPasting
import Batteries.Tactic.Lint

/-! Actual bodies and standard axioms of the complete Iso component operation API. -/

open CategoryTheory

#print axioms Pseudofunctor.modIsoApp_whiskerRightIso
#print axioms Pseudofunctor.modIsoApp_whiskerLeftIso
#print axioms Pseudofunctor.modIsoApp_associator
#print axioms Pseudofunctor.modIsoApp_leftUnitor
#print axioms Pseudofunctor.modIsoApp_rightUnitor

run_cmd Lean.Elab.Command.liftCoreM do
  let targets := #[
    (``Pseudofunctor.modIsoApp_whiskerRightIso, false),
    (``Pseudofunctor.modIsoApp_whiskerLeftIso, false),
    (``Pseudofunctor.modIsoApp_associator, false),
    (``Pseudofunctor.modIsoApp_leftUnitor, false),
    (``Pseudofunctor.modIsoApp_rightUnitor, false)
  ]
  let env ← Lean.getEnv
  let checks ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if checks.size != 1 then throwError "whole component pasting values: selected check count"
  for (target, isDefinition) in targets do
    let info ← Lean.getConstInfo target
    if Lean.isPrivateName target || info.isUnsafe || info.isPartial || info.type.hasSorry then
      throwError "whole component pasting values: invalid type {target}"
    match info with
    | .defnInfo value =>
        if !isDefinition || value.value.hasSorry then
          throwError "whole component pasting values: invalid actual definition {target}"
    | .thmInfo value =>
        if isDefinition || value.value.hasSorry then
          throwError "whole component pasting values: invalid actual theorem {target}"
    | _ => throwError "whole component pasting values: actual body unavailable {target}"
    if env.isAutoDecl target || env.isProjectionFn target || Lean.Linter.isDeprecated env target ||
        !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments target) then
      throwError "whole component pasting values: skipped {target}"
    for ax in (← Lean.collectAxioms target) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains ax then
        throwError "whole component pasting values: axiom {target}: {ax}"
    let results ← Batteries.Tactic.Lint.lintCore #[target] checks
    if results.size != 1 then throwError "whole component pasting values: result count {target}"
    for (check, findings) in results do
      if check.name != `unusedArguments || !findings.isEmpty then
        throwError "whole component pasting values: unused argument {target}"
    Lean.logInfo
      m!"whole component pasting values {target}: actual body+type/Std3/noSkip/unused0"

#lint only unusedArguments in MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoAppPasting

namespace CategoryTheory.Pseudofunctor

open scoped Bicategory Pseudofunctor.StrongTrans

universe wA vA uA wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F G : A ⥤ᵖ C} {η θ ι : F ⟶ G}

example (X : η ≅ θ) (Y : θ ≅ ι) (a : A) :
    modIsoApp (X ≪≫ Y) a = modIsoApp X a ≪≫ modIsoApp Y a := by
  apply Iso.ext
  rfl

example (X : η ≅ θ) (a : A) :
    modIsoApp X.symm a = (modIsoApp X a).symm := by
  apply Iso.ext
  rfl

example (a : A) : modIsoApp (Iso.refl η) a = Iso.refl (η.app a) := by
  apply Iso.ext
  rfl

end CategoryTheory.Pseudofunctor
