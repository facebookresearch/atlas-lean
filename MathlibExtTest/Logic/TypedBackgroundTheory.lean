/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.TypedBackgroundTheory

open TypedFirstOrder

namespace TypedBackgroundTheoryTest

private inductive Constant : List Bool → Bool → Type
  | value : Constant [] false

private inductive Predicate : List Bool → Type
  | accepts : Predicate [false]

private def signature : Signature Bool := ⟨Constant, Predicate⟩

private def interpretation (b : Bool) : Interpretation signature where
  carrier _ := Bool
  nonemptyCarrier _ := ⟨false⟩
  function f _ := by cases f; exact b
  relation r inputs := by cases r; exact inputs 0 = true

private def theory (b : Bool) : BackgroundTheory signature where
  interpretations := {interpretation b}
  nonempty := ⟨interpretation b, rfl⟩

private abbrev NoVariables : Bool → Type := fun _ ↦ Empty

private def constant : Term signature NoVariables [] false :=
  .app Constant.value (fun i ↦ Fin.elim0 i)

private def statement : Formula signature NoVariables [] :=
  .atom Predicate.accepts (fun i ↦ i.cases constant (fun j ↦ Fin.elim0 j))

-- The same sentence need not hold in different background theories.
example : (theory true).Valid statement := by
  intro M hM _
  have h : M = interpretation true := hM
  subst M
  rfl

example : ¬ (theory false).Valid statement := by
  intro h
  have hf : (false : Bool) = true :=
    h (interpretation false) rfl (fun _ x ↦ Empty.elim x)
  cases hf

-- A free variable is checked at every assignment, not just one.
private def openStatement : Formula signature (fun _ ↦ Unit) [] :=
  .equal (.free (s := false) ()) (.app Constant.value (fun i ↦ Fin.elim0 i))

example : ¬ (theory true).Valid openStatement := by
  intro h
  have hf : (false : Bool) = true := h (interpretation true) rfl (fun _ _ ↦ false)
  cases hf

-- Quantification binds a variable of its stated sort.
private def boundStatement : Formula signature NoVariables [] :=
  .all true (.equal (.bound BoundVariable.zero) (.bound BoundVariable.zero))

example : (theory false).Valid boundStatement := by
  intro M hM _
  have h : M = interpretation false := hM
  subst M
  intro a
  rfl

end TypedBackgroundTheoryTest
