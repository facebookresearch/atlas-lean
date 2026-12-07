/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.TerminalTransformation
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Pair
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Icon
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.IconStrongTransformation
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Constant
import all MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.ConstantTerminal
import all MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.UnitReduction
import all MathlibExt.CategoryTheory.Bicategory.Pasting.Unit
import Batteries.Tactic.Lint

/-! # Published constant/icon reuse preserves independent universes and original terminal laws -/

public section
noncomputable section

open CategoryTheory Category Bicategory Pseudofunctor
open Bicategory.IdentityLoop.TerminalComponent
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wC vC uC wD vD uD wT vT uT

section Generic

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {C : Type uC} [Bicategory.{wC, vC} C] {D : Type uD} [Bicategory.{wD, vD} D]

example (c : C) : A ⥤ᵖ C := Pseudofunctor.constant A c

example (c : C) (a : A) : (Pseudofunctor.constant A c).obj a = c :=
  Pseudofunctor.constant_obj A c a

example (c : C) {a b : A} (f : a ⟶ b) : (Pseudofunctor.constant A c).map f = 𝟙 c :=
  Pseudofunctor.constant_map A c f

example (c : C) {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    (Pseudofunctor.constant A c).map₂ η = 𝟙 (𝟙 c) := Pseudofunctor.constant_map₂ A c η

example (c : C) (a : A) : (Pseudofunctor.constant A c).mapId a = Iso.refl (𝟙 c) :=
  Pseudofunctor.constant_mapId A c a

example (c : C) {a b d : A} (f : a ⟶ b) (g : b ⟶ d) :
    (Pseudofunctor.constant A c).mapComp f g = (ρ_ (𝟙 c)).symm :=
  Pseudofunctor.constant_mapComp A c f g

example (K : C ⥤ᵖ D) (c : C) :
    (Pseudofunctor.constant A c).comp K ≌ Pseudofunctor.constant A (K.obj c) :=
  Pseudofunctor.constantImageEquivalence K c

example (K : C ⥤ᵖ D) (c : C) {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    ((Pseudofunctor.constant A c).comp K).map₂ η ▷
        (Pseudofunctor.constantImageEquivalence K c).hom.app b ≫
        ((Pseudofunctor.constantImageEquivalence K c).hom.naturality g).hom =
      ((Pseudofunctor.constantImageEquivalence K c).hom.naturality f).hom ≫
        (Pseudofunctor.constantImageEquivalence K c).hom.app a ◁
          (Pseudofunctor.constant A (K.obj c)).map₂ η :=
  Pseudofunctor.constantImageEquivalence_twoCell K c η

example {o : A → C} {F G : Pseudofunctor.WithObjects o} (α : Pseudofunctor.Icon F G) :
    F.functor ⟶ G.functor := Pseudofunctor.Icon.toStrongTrans α

end Generic

run_cmd Lean.Elab.Command.liftCoreM do
  for name in #[`CategoryTheory.Pseudofunctor.WithObjects, `CategoryTheory.Pseudofunctor.Icon] do
    let info ← Lean.getConstInfo name
    if info.type.hasSorry || info.isUnsafe || info.isPartial then
      throwError "invalid published structure {name}"
    match info with
    | .inductInfo _ => pure ()
    | _ => throwError "wrong native structure kind {name}"
    for ax in (← Lean.collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "nonstandard structure axiom {name}: {ax}"
    Lean.logInfo m!"{name}: actual native structure kind/type, safe, Std3"

run_cmd Lean.Elab.Command.liftCoreM do
  let rows : Array Lean.Name := #[
    `CategoryTheory.Pseudofunctor.pair,
    `CategoryTheory.Pseudofunctor.comp_pair,
    `CategoryTheory.Pseudofunctor.pair_swap,
    `CategoryTheory.Pseudofunctor.WithObjects.homFunctor,
    `CategoryTheory.Pseudofunctor.WithObjects.unit,
    `CategoryTheory.Pseudofunctor.WithObjects.compositor,
    `CategoryTheory.Pseudofunctor.Icon.refl,
    `CategoryTheory.Pseudofunctor.Icon.comp,
    `CategoryTheory.Pseudofunctor.Icon.ext,
    `CategoryTheory.Pseudofunctor.Icon.refl_comp,
    `CategoryTheory.Pseudofunctor.Icon.comp_refl,
    `CategoryTheory.Pseudofunctor.Icon.comp_assoc,
    `CategoryTheory.Pseudofunctor.Icon.symm,
    `CategoryTheory.Pseudofunctor.Icon.comp_symm,
    `CategoryTheory.Pseudofunctor.Icon.symm_comp,
    `CategoryTheory.Pseudofunctor.Icon.symm_comp_reverse,
    `CategoryTheory.Pseudofunctor.withObjectsGroupoid,
    `CategoryTheory.Pseudofunctor.WithObjects.onObjects,
    `CategoryTheory.Pseudofunctor.WithObjects.onObjects_eq,
    `CategoryTheory.Pseudofunctor.Icon.normalizedStrong,
    `CategoryTheory.Pseudofunctor.Icon.normalizedStrong_app,
    `CategoryTheory.Pseudofunctor.Icon.normalizedStrong_naturality,
    `CategoryTheory.Pseudofunctor.Icon.toStrongTrans,
    `CategoryTheory.Pseudofunctor.constant,
    `CategoryTheory.Pseudofunctor.constant_obj,
    `CategoryTheory.Pseudofunctor.constant_map,
    `CategoryTheory.Pseudofunctor.constant_map₂,
    `CategoryTheory.Pseudofunctor.constant_mapId,
    `CategoryTheory.Pseudofunctor.constant_mapComp,
    `CategoryTheory.Pseudofunctor.constant_pair_id,
    `CategoryTheory.Pseudofunctor.id_pair_constant,
    `CategoryTheory.Pseudofunctor.constantImageSource,
    `CategoryTheory.Pseudofunctor.constantImageTarget,
    `CategoryTheory.Pseudofunctor.constantImageHomIso,
    `CategoryTheory.Pseudofunctor.constantImageHomIso_app,
    `CategoryTheory.Pseudofunctor.constantImage_unit,
    `CategoryTheory.Pseudofunctor.constantImage_composition,
    `CategoryTheory.Pseudofunctor.constantImageIcon,
    `CategoryTheory.Pseudofunctor.constantImageNormalizedEquivalence,
    `CategoryTheory.Pseudofunctor.constantImageEquivalence,
    `CategoryTheory.Pseudofunctor.constantImageEquivalence_hom_heq,
    `CategoryTheory.Pseudofunctor.constantImageEquivalence_twoCell,
    `CategoryTheory.Bicategory.IdentityLoop.TerminalComponent.constantSection,
    `CategoryTheory.Bicategory.IdentityLoop.TerminalComponent.normalizationEquivalence,
    `CategoryTheory.Bicategory.IdentityLoop.TerminalComponent.originalMapComp,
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

#lint only unusedArguments in MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Pair
#lint only unusedArguments in MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Icon
#lint only unusedArguments in
  MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.IconStrongTransformation
#lint only unusedArguments in MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Constant
#lint only unusedArguments in
  MathlibExt.CategoryTheory.Bicategory.HomotopyFixedPoint.ConstantTerminal
#lint only unusedArguments in MathlibExt.CategoryTheory.Bicategory.Pasting.Unit

end
end
