/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.Named.Stlc.Structural

/-!
# Tests for named STLC structural lemmas
-/

namespace Cslib.Languages.LambdaCalculus.Named.Stlc

inductive TestName where
  | x
  | y
  deriving DecidableEq, Repr

open TestName Ty

private def idBool : Term TestName := .abs TestName.x .bool (.var TestName.x)

private theorem idBool_typed : HasType Context.empty idBool (.bool ⇒ .bool) := by
  apply HasType.abs
  exact HasType.var (by simp [Context.bind])

private theorem idBool_value : Value idBool := by
  unfold idBool
  exact Value.abs TestName.x .bool (.var TestName.x)

example : Value idBool := idBool_value

example : (.tru : Term TestName) = .tru ∨ (.tru : Term TestName) = .fls :=
  canonical_forms_bool HasType.tru Value.tru

example : ∃ (z : TestName) (body : Term TestName), idBool = .abs z .bool body :=
  canonical_forms_arr idBool_typed idBool_value

example : ∃ A, Context.bind (Context.empty : Context TestName) TestName.x .bool TestName.x =
    some A := by
  apply free_in_context (HasType.var (by simp [Context.bind]) :
    HasType (Context.bind Context.empty TestName.x .bool) (.var TestName.x) .bool)
  simp [Term.freeVars]

example :
    HasType Context.empty (Term.subst TestName.x .fls (.app idBool .tru)) .bool := by
  simp only [Term.subst, idBool]
  exact HasType.app idBool_typed HasType.tru

example : HasType Context.empty (Term.subst TestName.x .tru (.var TestName.x)) .bool := by
  apply substitution_preserves_typing (Γ := Context.empty) (U := .bool)
  · exact HasType.var (by simp [Context.bind])
  · exact HasType.tru

example :
    HasType
      (Context.bind (Context.bind (Context.empty : Context TestName) TestName.x .bool)
        TestName.y .bool)
      (.var TestName.x) .bool := by
  apply context_invariance
    (Γ := Context.bind (Context.empty : Context TestName) TestName.x .bool)
    (HasType.var (by simp [Context.bind]))
  intro z hz
  simp only [Term.freeVars, Finset.mem_singleton] at hz
  subst z
  simp [Context.bind]

end Cslib.Languages.LambdaCalculus.Named.Stlc
