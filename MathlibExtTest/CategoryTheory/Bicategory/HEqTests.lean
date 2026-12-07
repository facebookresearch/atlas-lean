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

import MathlibExt.CategoryTheory.Bicategory.HEq
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Batteries.Tactic.Lint

/-!
# Neutral bicategorical heterogeneous composition clients

Check the relocated API with arbitrary endpoint equalities, including its
specialization to the native pseudofunctor bicategory. No strict category
structure or identification of source and target universes is assumed.
-/

namespace CategoryTheory.Bicategory.HEqTests

open scoped CategoryTheory.Bicategory

universe w v u wA vA uA wB vB uB

variable {H : Type u} [Bicategory.{w, v} H]

example {X Y Z X' Y' Z' : H}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') :=
  heq_bicat_comp hX hY hZ hf hg

example {A B C : H} {χ χ' : A ⟶ B} (hχ : χ = χ')
    {M M' : B ⟶ C} (hM : M = M') {N N' : B ⟶ C} (hN : N = N')
    {Γ : M ⟶ N} {Γ' : M' ⟶ N'} (hΓ : HEq Γ Γ') :
    HEq (χ ◁ Γ) (χ' ◁ Γ') :=
  heq_whiskerLeft hχ hM hN hΓ

example {A B C : H} {M M' : A ⟶ B} (hM : M = M') {N N' : A ⟶ B} (hN : N = N')
    {α α' : B ⟶ C} (hα : α = α')
    {Γ : M ⟶ N} {Γ' : M' ⟶ N'} (hΓ : HEq Γ Γ') :
    HEq (Γ ▷ α) (Γ' ▷ α') := by
  fail_if_success exact heq_whiskerLeft hM hN hα hΓ
  exact heq_whiskerRight hM hN hα hΓ

#check (show
  ∀ {H : Type u} [Bicategory.{w, v} H]
    {X Y Z X' Y' Z' : H}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (_ : X = X') (_ : Y = Y') (_ : Z = Z')
    (_ : HEq f f') (_ : HEq g g'), HEq (f ≫ g) (f' ≫ g')
  from @CategoryTheory.Bicategory.heq_bicat_comp)

#check (show
  ∀ {H : Type u} [Bicategory.{w, v} H] {A B C : H}
    {χ χ' : A ⟶ B} (_ : χ = χ')
    {M M' : B ⟶ C} (_ : M = M') {N N' : B ⟶ C} (_ : N = N')
    {Γ : M ⟶ N} {Γ' : M' ⟶ N'} (_ : HEq Γ Γ'),
    HEq (χ ◁ Γ) (χ' ◁ Γ')
  from @CategoryTheory.Bicategory.heq_whiskerLeft)

#check (show
  ∀ {H : Type u} [Bicategory.{w, v} H] {A B C : H}
    {M M' : A ⟶ B} (_ : M = M') {N N' : A ⟶ B} (_ : N = N')
    {α α' : B ⟶ C} (_ : α = α')
    {Γ : M ⟶ N} {Γ' : M' ⟶ N'} (_ : HEq Γ Γ'),
    HEq (Γ ▷ α) (Γ' ▷ α')
  from @CategoryTheory.Bicategory.heq_whiskerRight)

open scoped Pseudofunctor.StrongTrans

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]

local instance pseudofunctorBicategory : Bicategory (Pseudofunctor A B) :=
  inferInstance

example {F0 F1 G0 G1 H0 H1 : Pseudofunctor A B}
    {eta0 : Pseudofunctor.StrongTrans F0 G0}
    {eta1 : Pseudofunctor.StrongTrans F1 G1}
    {theta0 : Pseudofunctor.StrongTrans G0 H0}
    {theta1 : Pseudofunctor.StrongTrans G1 H1}
    (hF : F0 = F1) (hG : G0 = G1) (hH : H0 = H1)
    (hEta : HEq eta0 eta1) (hTheta : HEq theta0 theta1) :
    HEq
      (@CategoryStruct.comp (Pseudofunctor A B)
        pseudofunctorBicategory.toCategoryStruct F0 G0 H0 eta0 theta0)
      (@CategoryStruct.comp (Pseudofunctor A B)
        pseudofunctorBicategory.toCategoryStruct F1 G1 H1 eta1 theta1) :=
  @heq_bicat_comp (Pseudofunctor A B) pseudofunctorBicategory
    F0 G0 H0 F1 G1 H1 eta0 theta0 eta1 theta1 hF hG hH hEta hTheta

end CategoryTheory.Bicategory.HEqTests

#check @CategoryTheory.Bicategory.heq_bicat_comp

/-- info: 'CategoryTheory.Bicategory.heq_bicat_comp' does not depend on any axioms -/
#guard_msgs in
#print axioms CategoryTheory.Bicategory.heq_bicat_comp

/-- info: 'CategoryTheory.Bicategory.heq_whiskerLeft' does not depend on any axioms -/
#guard_msgs in
#print axioms CategoryTheory.Bicategory.heq_whiskerLeft

/-- info: 'CategoryTheory.Bicategory.heq_whiskerRight' does not depend on any axioms -/
#guard_msgs in
#print axioms CategoryTheory.Bicategory.heq_whiskerRight

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[``CategoryTheory.Bicategory.heq_bicat_comp,
    ``CategoryTheory.Bicategory.heq_whiskerLeft, ``CategoryTheory.Bicategory.heq_whiskerRight]
  if declarations.size != 3 || declarations.toList.eraseDups.length != 3 then
    throwError "bicategorical HEq audit requires three distinct declarations"
  for name in declarations do
    unless (← Lean.collectAxioms name).isEmpty do
      throwError "unexpected axiom in {name}"
  let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  let results ← Batteries.Tactic.Lint.lintCore declarations linters
  for (_, findings) in results do
    if !findings.isEmpty then
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
