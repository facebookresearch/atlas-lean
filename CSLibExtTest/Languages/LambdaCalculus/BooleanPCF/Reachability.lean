/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.BooleanPCF.Reachability

/-! # Boolean PCF reachability fixtures -/

namespace Cslib.Languages.LambdaCalculus.BooleanPCF

private def errorProgram : {M : Expr // IsProgram M} :=
  ⟨.fail, ⟨.unit, HasType.fail⟩⟩

-- An initial failure is already a yes-instance, with no reduction needed.
example : errorProgram ∈ reachabilityProblem.1 :=
  (reachabilityProblem.property errorProgram).2 Relation.ReflTransGen.refl

private def conditional : {M : Expr // IsProgram M} :=
  ⟨.ite .tt .fail .unit, ⟨.unit, HasType.ite .tt .fail .unit⟩⟩

example : conditional ∈ reachabilityProblem.1 :=
  (reachabilityProblem.property conditional).2
    (Relation.ReflTransGen.single (Step.ctx .hole HeadStep.iteTrue))

private def argumentError : {M : Expr // IsProgram M} :=
  ⟨.app (.lam .unit) .fail, ⟨.unit, HasType.app (τ₂ := Ty.bool) (.lam .unit) .fail⟩⟩

-- A failing argument in an evaluation context propagates through the application.
example : argumentError ∈ reachabilityProblem.1 :=
  (reachabilityProblem.property argumentError).2
    (Relation.ReflTransGen.single (Step.fail (.appR (.lam .unit) (.lam .unit) .hole)))

private def unitProgram : {M : Expr // IsProgram M} :=
  ⟨.unit, ⟨.unit, HasType.unit⟩⟩

private theorem unit_cannot_step {N : Expr} (h : Step .unit N) : False := by
  generalize heq : Expr.unit = M at h
  cases h with
  | ctx E hstep =>
    cases E with
    | hole => cases hstep <;> simp [ECtx.fill] at heq
    | appL => simp [ECtx.fill] at heq
    | appR => simp [ECtx.fill] at heq
    | ite => simp [ECtx.fill] at heq
  | fail E => cases E <;> simp [ECtx.fill] at heq

example : unitProgram ∉ reachabilityProblem.1 := by
  intro h
  have hsteps : Steps .unit .fail := (reachabilityProblem.property unitProgram).1 h
  rcases Relation.ReflTransGen.cases_head hsteps with heq | ⟨_, hstep, _⟩
  · cases heq
  · exact unit_cannot_step hstep

-- Function-valued terms and free variables are not instances of the problem.
example : ¬ IsProgram (.lam .fail) := by
  rintro ⟨b, h⟩
  cases h

example : ¬ IsProgram (.var 0) := by
  rintro ⟨b, h⟩
  cases h with
  | var hlookup => simp at hlookup

-- Unfolding substitutes for the recursive name at index 1, not the argument at index 0.
private def recursiveBody : Expr := .app (.var 1) (.var 0)

example : Step (.fix recursiveBody) (.lam (.app (.fix recursiveBody) (.var 0))) :=
  Step.ctx .hole HeadStep.fix

end Cslib.Languages.LambdaCalculus.BooleanPCF
