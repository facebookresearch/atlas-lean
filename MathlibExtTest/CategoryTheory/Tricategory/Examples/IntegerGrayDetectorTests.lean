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

public import MathlibExt.CategoryTheory.Tricategory.Examples.IntegerGrayDetector
import Batteries.Tactic.Lint

/-! Public clients of the integer Gray-category and its original compositor. -/

@[expose] public section

namespace CategoryTheory.Tricategory.Examples.IntegerGrayTests

open IntegerGray Bicategory GrayCategoryStruct GrayCategoryOps
attribute [local instance] GrayCategoryStruct.homBicategory GrayCategoryStruct.homStrict

local instance : GrayCategory Obj := grayCategory

@[instance_reducible]
noncomputable def public_full_tricategory : Tricategory.{0, 0, 0, 0} Obj :=
  underlyingTricategory

theorem tensorator_two_three_label :
    NonsymmetricBraidedWitness.label
      (GrayCategory.tensorator (B := Obj) (a := pt) (b := pt) (c := pt)
        (f := star) (f' := star) (g := star) (g' := star)
        (NonsymmetricBraidedWitness.Bichar.mk 2)
        (NonsymmetricBraidedWitness.Bichar.mk 3)).hom = 6 := rfl

theorem public_nonidentity_tensorator :
    (GrayCategory.tensorator (B := Obj) (a := pt) (b := pt) (c := pt)
      (f := star) (f' := star) (g := star) (g' := star) oneCell oneCell).hom ≠
      𝟙 (MonoidalCategory.tensorObj oneCell oneCell) :=
  tensorator_one_one_ne_id

theorem compositor_labels_are_distinct :
    let p : (pt ⟶ pt) × (pt ⟶ pt) := (star, star)
    let u : p ⟶ p := (zeroCell, oneCell)
    let v : p ⟶ p := (oneCell, zeroCell)
    let C := underlyingTricategory.toTricategoryCells.toTricategoryData.toTricategoryStruct.comp'
      (a := pt) (b := pt) (c := pt)
    NonsymmetricBraidedWitness.label (C.mapComp u v).hom ≠
      NonsymmetricBraidedWitness.label (C.mapComp v u).hom := by
  dsimp only
  rw [induced_compositor_label, reversed_placement_compositor_label]
  decide

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let targets := #[(``public_full_tricategory, true),
    (``tensorator_two_three_label, false), (``public_nonidentity_tensorator, false),
    (``compositor_labels_are_distinct, false)]
  for (target, isDefinition) in targets do
    let info ← Lean.getConstInfo target
    if Lean.isPrivateName target || info.isUnsafe || info.isPartial || info.type.hasSorry then
      throwError "invalid integer Gray public client type"
    match info with
    | .defnInfo v =>
      if !isDefinition || v.value.hasSorry then throwError "invalid integer Gray client definition"
    | .thmInfo v =>
      if isDefinition || v.value.hasSorry then throwError "invalid integer Gray client theorem"
    | _ => throwError "invalid integer Gray client kind"
    if env.isAutoDecl target || env.isProjectionFn target ||
        Lean.Linter.isDeprecated env target ||
        !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments target) then
      throwError "integer Gray public client skipped"
    for ax in (← Lean.collectAxioms target) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains ax then
        throwError "integer Gray public client axiom {ax}"
    let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
    if linters.size != 1 then throwError "integer Gray client selected count"
    for linter in linters do
      if linter.name != `unusedArguments then throwError "integer Gray client selected name"
    let results ← Batteries.Tactic.Lint.lintCore #[target] linters
    if results.size != 1 then throwError "integer Gray client returned count"
    for (linter, findings) in results do
      if linter.name != `unusedArguments || !findings.isEmpty then
        throwError "integer Gray client returned/findings"
    Lean.logInfo m!"integer Gray public client {target}: \
      actual body+type/Std3/no-skip/unusedArguments0"

end CategoryTheory.Tricategory.Examples.IntegerGrayTests
