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

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Coherence.Unit
import Batteries.Tactic.Lint

/-!
# Imported heterogeneous precomposition unit-padding contract

This ordinary public importer keeps all six independently quantified universe
levels, three different point objects, original sigma/epsilon values and all
three whole/hom/reversed-inverse conclusions. It requires the exact existing
Coherence.Unit interface; no implementation is reproduced here.
-/

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe wFreshB wFreshC vFreshB vFreshC uFreshB uFreshC

example
    (B : Type uFreshB) [Bicategory.{wFreshB, vFreshB} B]
    (C : Type uFreshC) [Bicategory.{wFreshC, vFreshC} C]
    (G0 G1 G2 : B ⥤ᵖ C)
    (eta : StrongTrans G0 G1) (theta : StrongTrans G1 G2) (b : B) :
    let i : b ⟶ b := 𝟙 b
    let x0 := G0.obj b
    let x1 := G1.obj b
    let x2 := G2.obj b
    let PC00 := x0 ⟶ x0
    let HC00 : Category PC00 := @Bicategory.homCategory C inferInstance x0 x0
    let PC11 := x1 ⟶ x1
    let HC11 : Category PC11 := @Bicategory.homCategory C inferInstance x1 x1
    let PC01 := x0 ⟶ x1
    let HC01 : Category PC01 := @Bicategory.homCategory C inferInstance x0 x1
    let PC12 := x1 ⟶ x2
    let HC12 : Category PC12 := @Bicategory.homCategory C inferInstance x1 x2
    let PC02 := x0 ⟶ x2
    let HC02 : Category PC02 := @Bicategory.homCategory C inferInstance x0 x2
    let j0 : PC00 := 𝟙 x0
    let j1 : PC11 := 𝟙 x1
    let n0 : PC00 := G0.map i
    let n1 : PC11 := G1.map i
    let u : PC01 := eta.app b
    let v : PC12 := theta.app b
    let g : PC02 := u ≫ v
    let d0 : PC00 := G0.map (i ≫ i)
    let epsilon0 : @Iso PC00 HC00 n0 j0 := G0.mapId b
    let epsilon1 : @Iso PC11 HC11 n1 j1 := G1.mapId b
    let l0 : @Iso PC00 HC00 n0 d0 :=
      G0.map₂Iso (a := b) (b := b) (f := i) (g := i ≫ i) (λ_ i).symm
    let c0 : @Iso PC00 HC00 d0 (n0 ≫ n0) := G0.mapComp i i
    let sigma : @Iso PC01 HC01 (n0 ≫ u) (u ≫ n1) := eta.naturality i
    let tauU : @Iso PC01 HC01 (n0 ≫ u) u :=
      whiskerRightIso epsilon0 u ≪≫ λ_ u
    let tauV : @Iso PC12 HC12 (n1 ≫ v) v :=
      whiskerRightIso epsilon1 v ≪≫ λ_ v
    let tauG : @Iso PC02 HC02 (n0 ≫ g) g :=
      whiskerRightIso epsilon0 g ≪≫ λ_ g
    let E8 : @Iso PC02 HC02 (n0 ≫ g) ((n0 ≫ u) ≫ (n1 ≫ v)) :=
      whiskerRightIso l0 g ≪≫ whiskerRightIso c0 g ≪≫
        (α_ n0 n0 g) ≪≫ whiskerLeftIso n0 (α_ n0 u v).symm ≪≫
        whiskerLeftIso n0 (whiskerRightIso sigma v) ≪≫
        (α_ n0 (u ≫ n1) v).symm ≪≫
        whiskerRightIso (α_ n0 u n1).symm v ≪≫ (α_ (n0 ≫ u) n1 v)
    (E8 ≪≫ whiskerRightIso tauU (n1 ≫ v) ≪≫ whiskerLeftIso u tauV) = tauG ∧
      E8.hom ≫ (tauU.hom ▷ (n1 ≫ v)) ≫ (u ◁ tauV.hom) = tauG.hom ∧
      (u ◁ tauV.inv) ≫ (tauU.inv ▷ (n1 ≫ v)) ≫ E8.inv = tauG.inv :=
  preComp_unitPadding B C G0 G1 G2 eta theta b

end CategoryTheory.Pseudofunctor

run_cmd Lean.Elab.Command.liftCoreM do
  let targets := #[``CategoryTheory.Pseudofunctor.preComp_unitPadding]
  if targets.size != 1 || targets.toList.eraseDups.length != 1 then
    throwError "public unit padding requires one interface"
  let env ← Lean.getEnv
  for target in targets do
    let info ← Lean.getConstInfo target
    if Lean.isPrivateName target || info.isUnsafe || info.isPartial ||
        info.type.hasSorry then
      throwError "invalid public unit-padding interface"
    if env.isAutoDecl target || env.isProjectionFn target ||
        Lean.Linter.isDeprecated env target then
      throwError "public unit-padding interface is skipped by native lint"
    if !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments target) then
      throwError "public unit-padding interface has lint suppression"
    for axiomName in (← Lean.collectAxioms target) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains axiomName then
        throwError "unexpected public unit-padding axiom {axiomName}"
  let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if linters.size != 1 then throwError "public unit-padding linter is not singular"
  for linter in linters do
    if linter.name != `unusedArguments then throwError "incorrect public unit-padding linter"
  let results ← Batteries.Tactic.Lint.lintCore targets linters
  if results.size != 1 then throwError "public unit-padding result is not singular"
  for (_, findings) in results do
    if !findings.isEmpty then
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
  Lean.logInfo m!"public precomposition unit padding: one full six-axis client checked"
