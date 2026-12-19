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

public import MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.UnitReduction
import all MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.UnitReduction
import all MathlibExt.CategoryTheory.Bicategory.Pasting.Unit
import Batteries.Tactic.Lint

/-! # Generic unit-square reuse keeps every original weak-source morphism law -/

public section

open CategoryTheory Category Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]
  {x y : B} {Θx : x ⟶ x} {Θy : y ⟶ y}

example (Mx : Θx ≅ 𝟙 x) (My : Θy ≅ 𝟙 y) (f : x ⟶ y) :
    (Bicategory.unitNaturalityIso f Mx My).inv =
      Mx.hom ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv ≫ f ◁ My.inv :=
  Bicategory.unitNaturalityIso_inv f Mx My

example (Mx : Θx ≅ 𝟙 x) (My : Θy ≅ 𝟙 y) (f : x ⟶ y) :
    (Bicategory.unitNaturalityIso f Mx My).hom =
      f ◁ My.hom ≫ (ρ_ f).hom ≫ (λ_ f).inv ≫ Mx.inv ▷ f :=
  Bicategory.unitNaturalityIso_hom f Mx My

example (Mx : Θx ≅ 𝟙 x) (My : Θy ≅ 𝟙 y) (f : x ⟶ y) :
    (Bicategory.unitNaturalityIso f Mx My).inv ≫ f ◁ My.hom ≫ (ρ_ f).hom =
      Mx.hom ▷ f ≫ (λ_ f).hom := unitNaturalityIso_unit Mx My f

example (Mx : Θx ≅ 𝟙 x) (My : Θy ≅ 𝟙 y) {f g : x ⟶ y} (β : f ⟶ g) :
    Θx ◁ β ≫ (Bicategory.unitNaturalityIso g Mx My).inv =
      (Bicategory.unitNaturalityIso f Mx My).inv ≫ β ▷ Θy :=
  unitNaturalityIso_inv_naturality Mx My β

example (Mx : Θx ≅ 𝟙 x) (My : Θy ≅ 𝟙 y) (f : x ⟶ y) (m : Θx ≫ f ≅ f ≫ Θy)
    (hm : m.hom ≫ f ◁ My.hom ≫ (ρ_ f).hom = Mx.hom ▷ f ≫ (λ_ f).hom) :
    m = (Bicategory.unitNaturalityIso f Mx My).symm := unitNaturalityIso_unique Mx My f m hm

run_cmd Lean.Elab.Command.liftCoreM do
  let rows : Array Lean.Name := #[
    `CategoryTheory.Bicategory.unitNaturalityIso_unit,
    `CategoryTheory.Bicategory.unitNaturalityIso_unique,
    `CategoryTheory.Bicategory.unitNaturalityIso_inv_naturality]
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

end
