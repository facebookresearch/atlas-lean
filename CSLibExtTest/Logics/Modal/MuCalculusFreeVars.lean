/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.MuCalculusFreeVars

open Cslib.Modal Cslib.Modal.MuCalculus

-- The innermost index 1 is bound by `nu`; index 3 survives both binders as index 1.
private def nested : MuFormula Unit :=
  .nu (.and (.var 1) (.box (.mu (.or (.var 1) (.var 3)))))

private theorem nested_freeVars : nested.freeVars = {0, 1} := by decide

example {W : Type*} (M : KripkeModel W Unit) (env env' : Nat → W → Prop)
    (h₀ : env 0 = env' 0) (h₁ : env 1 = env' 1) : sat M env nested = sat M env' nested := by
  apply sat_eq_of_eqOn_freeVars
  intro n hn
  rw [nested_freeVars] at hn
  have h : n = 0 ∨ n = 1 := by simpa using hn
  rcases h with rfl | rfl
  · exact h₀
  · exact h₁

example {W : Type*} (M : KripkeModel W Unit) (env env' : Nat → W → Prop) :
    sat M env (.mu (.var 0)) = sat M env' (.mu (.var 0)) :=
  sat_eq_of_freeVars_empty M _ (by decide) env env'

private def oneWorld : KripkeModel Unit Unit where
  nonempty_world := ⟨()⟩
  rel _ _ := False
  valuation _ _ := False

-- The binder cannot make its genuinely free variable independent of the environment.
example : sat oneWorld (fun n _ => n = 0) (.mu (.var 1)) () ∧
    ¬ sat oneWorld (fun _ _ => False) (.mu (.var 1)) () := by
  constructor
  · intro S pre
    exact pre () rfl
  · intro h
    exact h (fun _ => False) (fun _ hf => hf)
