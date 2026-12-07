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

import MathlibExt.CategoryTheory.Tricategory.Basic
import Batteries.Tactic.Lint

/-!
# Public whiskering comparison API regressions

These tests keep all four tricategory universe parameters independent and
exercise the whole unit/composition comparisons and their named-argument API.
-/

namespace CategoryTheory
open Bicategory TricategoryStruct
open scoped CategoryTheory.Bicategory
universe xAbi wAbi vAbi uAbi
variable {T : Type uAbi} [TricategoryStruct.{xAbi, wAbi, vAbi, uAbi} T]
  {a b c : T}

example (f : a ⟶ b) {p q r : b ⟶ c} (u : p ⟶ q) (v : q ⟶ r) :
    whiskerLeftComp f u v = (preComp f c).mapComp u v ∧
    (whiskerLeftId f p).hom = ((preComp f c).mapId p).hom ∧
    (whiskerLeftId f p).inv = ((preComp f c).mapId p).inv ∧
    (whiskerLeftComp f u v).hom = ((preComp f c).mapComp u v).hom ∧
    (whiskerLeftComp f u v).inv = ((preComp f c).mapComp u v).inv := by
  exact ⟨
    TricategoryStruct.whiskerLeftComp_eq (B := T) (a := a) (b := b) (c := c)
      (f := f) (p := p) (q := q) (r := r) (u := u) (v := v),
    CategoryTheory.preComp_mapId_hom (B := T) (a := a) (b := b)
      (f := f) (c := c) (g := p),
    CategoryTheory.preComp_mapId_inv (B := T) (a := a) (b := b)
      (f := f) (c := c) (g := p),
    CategoryTheory.preComp_mapComp_hom (B := T) (a := a) (b := b)
      (f := f) (c := c) (g := p) (h := q) (k := r) (u := u) (v := v),
    CategoryTheory.preComp_mapComp_inv (B := T) (a := a) (b := b)
      (f := f) (c := c) (g := p) (h := q) (k := r) (u := u) (v := v)⟩

example {p q r : a ⟶ b} (u : p ⟶ q) (v : q ⟶ r) (h : b ⟶ c) :
    whiskerRightComp u v h = (postComp a h).mapComp u v ∧
    (whiskerRightId p h).hom = ((postComp a h).mapId p).hom ∧
    (whiskerRightId p h).inv = ((postComp a h).mapId p).inv ∧
    (whiskerRightComp u v h).hom = ((postComp a h).mapComp u v).hom ∧
    (whiskerRightComp u v h).inv = ((postComp a h).mapComp u v).inv := by
  exact ⟨
    TricategoryStruct.whiskerRightComp_eq (B := T) (a := a) (b := b) (c := c)
      (p := p) (q := q) (r := r) (u := u) (v := v) (h := h),
    CategoryTheory.postComp_mapId_hom (B := T) (b := b) (c := c)
      (a := a) (h := h) (f := p),
    CategoryTheory.postComp_mapId_inv (B := T) (b := b) (c := c)
      (a := a) (h := h) (f := p),
    CategoryTheory.postComp_mapComp_hom (B := T) (b := b) (c := c)
      (a := a) (h := h) (f := p) (g := q) (k := r) (u := u) (v := v),
    CategoryTheory.postComp_mapComp_inv (B := T) (b := b) (c := c)
      (a := a) (h := h) (f := p) (g := q) (k := r) (u := u) (v := v)⟩
example (f : a ⟶ b) {g h : b ⟶ c} {η θ : g ⟶ h} (Γ : η ⟶ θ) :
    (preComp f c).map₂ Γ = comp'.map₂ (𝟙 (𝟙 f), Γ) :=
  TricategoryStruct.preComp_map₂ (B := T) (a := a) (b := b) (c := c)
    (f := f) (g := g) (h := h) (η := η) (θ := θ) (Γ := Γ)

example {f g : a ⟶ b} {η θ : f ⟶ g} (Γ : η ⟶ θ) (h : b ⟶ c) :
    (postComp a h).map₂ Γ = comp'.map₂ (Γ, 𝟙 (𝟙 h)) :=
  TricategoryStruct.postComp_map₂ (B := T) (a := a) (b := b) (c := c)
    (f := f) (g := g) (η := η) (θ := θ) (Γ := Γ) (h := h)

end CategoryTheory

#lint only unusedArguments in MathlibExt.CategoryTheory.Tricategory.Basic

run_cmd Lean.Elab.Command.liftCoreM do
  let targets := #[
    ``CategoryTheory.TricategoryStruct.whiskerLeftComp_eq,
    ``CategoryTheory.TricategoryStruct.whiskerRightComp_eq,
    ``CategoryTheory.preComp_mapId_hom, ``CategoryTheory.preComp_mapId_inv,
    ``CategoryTheory.preComp_mapComp_hom, ``CategoryTheory.preComp_mapComp_inv,
    ``CategoryTheory.postComp_mapId_hom, ``CategoryTheory.postComp_mapId_inv,
    ``CategoryTheory.postComp_mapComp_hom, ``CategoryTheory.postComp_mapComp_inv]
  if targets.size != 10 || targets.toList.eraseDups.length != 10 then
    throwError "comparison guard requires ten distinct exact public names"
  let env ← Lean.getEnv
  let rec binders (ty : Lean.Expr) : List (Lean.Name × Lean.BinderInfo) :=
    match ty with
    | .forallE name _ body bi => (name, bi) :: binders body
    | _ => []
  for target in targets do
    let info ← Lean.getConstInfo target
    if Lean.isPrivateName target || info.isUnsafe || info.isPartial ||
        info.type.hasSorry then
      throwError "invalid public comparison interface {target}"
    if env.isAutoDecl target || env.isProjectionFn target ||
        Lean.Linter.isDeprecated env target then
      throwError "unsupported lint skip for {target}"
    if !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments target) then
      throwError "unusedArguments suppression on {target}"
    let expectedC := if target == ``CategoryTheory.TricategoryStruct.whiskerLeftComp_eq ||
        target == ``CategoryTheory.TricategoryStruct.whiskerRightComp_eq
      then Lean.BinderInfo.implicit else Lean.BinderInfo.default
    if !((binders info.type).any fun p => p.1 == `c && p.2 == expectedC) then
      throwError "comparison c binderInfo ABI changed at {target}"
    for axiomName in (← Lean.collectAxioms target) do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains axiomName then
        throwError "unexpected recursive comparison axiom {axiomName}"
  let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if linters.size != 1 then throwError "comparison linter selection is not singular"
  for linter in linters do
    if linter.name != `unusedArguments then throwError "wrong selected comparison linter"
  let results ← Batteries.Tactic.Lint.lintCore targets linters
  if results.size != 1 then throwError "comparison lint result is not singular"
  for (linter, findings) in results do
    if linter.name != `unusedArguments then throwError "wrong returned comparison linter"
    if !findings.isEmpty then
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
  Lean.logInfo m!"ten comparison interfaces: full fresh-four-axis clients and Std3 guard"
