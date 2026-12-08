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

-- A context around a term can yield `tt` only when its hole is the whole expression.
private theorem eq_tt_of_fill_eq_tt {E : ECtx} {M : Expr} (h : E.fill M = .tt) : M = .tt := by
  cases E with
  | hole => exact h
  | appL => simp [ECtx.fill] at h
  | appR => simp [ECtx.fill] at h
  | ite => simp [ECtx.fill] at h

-- Only the guard is an evaluation position; neither branch is active before selection.
private theorem ite_true_step_target {yes no target : Expr}
    (h : Step (.ite .tt yes no) target) : target = yes := by
  generalize hsource : Expr.ite .tt yes no = source at h
  cases h with
  | @ctx E M N hhead =>
    cases E with
    | hole =>
      cases hhead with
      | beta => simp [ECtx.fill] at hsource
      | iteTrue =>
        exact congrArg (fun e : Expr => match e with
          | .ite _ t _ => t
          | _ => .unit) hsource.symm
      | iteFalse => simp [ECtx.fill] at hsource
      | fix => simp [ECtx.fill] at hsource
    | appL => simp [ECtx.fill] at hsource
    | appR => simp [ECtx.fill] at hsource
    | ite E a b =>
      have htest : E.fill M = .tt :=
        congrArg (fun e : Expr => match e with
          | .ite c _ _ => c
          | _ => .unit) hsource.symm
      have hm : M = .tt := eq_tt_of_fill_eq_tt htest
      subst M
      cases hhead
  | fail E =>
    cases E with
    | hole => simp [ECtx.fill] at hsource
    | appL => simp [ECtx.fill] at hsource
    | appR => simp [ECtx.fill] at hsource
    | ite E a b =>
      have htest : E.fill .fail = .tt :=
        congrArg (fun e : Expr => match e with
          | .ite c _ _ => c
          | _ => .unit) hsource.symm
      cases (eq_tt_of_fill_eq_tt htest)

private def twoStepFailure : {M : Expr // IsProgram M} :=
  ⟨.ite .tt (.ite .tt .fail .unit) .unit,
    ⟨.unit, HasType.ite .tt (HasType.ite .tt .fail .unit) .unit⟩⟩

-- Two steps suffice, but neither zero nor one step reaches failure.
example : twoStepFailure.val ≠ .fail ∧ ¬ Step twoStepFailure.val .fail ∧
    (∃ mid, Step twoStepFailure.val mid ∧ Step mid .fail) ∧
    twoStepFailure ∈ reachabilityProblem.1 := by
  have first : Step twoStepFailure.val (.ite .tt .fail .unit) := Step.ctx .hole HeadStep.iteTrue
  have second : Step (.ite .tt .fail .unit) .fail := Step.ctx .hole HeadStep.iteTrue
  refine ⟨?_, ?_, ⟨_, first, second⟩, ?_⟩
  · intro h
    change Expr.ite .tt (.ite .tt .fail .unit) .unit = Expr.fail at h
    cases h
  · intro h
    change Step (.ite .tt (.ite .tt .fail .unit) .unit) .fail at h
    have heq : Expr.fail = .ite .tt .fail .unit := ite_true_step_target h
    cases heq
  · exact (reachabilityProblem.property twoStepFailure).2
      (Relation.ReflTransGen.head first (Relation.ReflTransGen.single second))

private def untakenFailure : {M : Expr // IsProgram M} :=
  ⟨.ite .tt .unit .fail, ⟨.unit, HasType.ite .tt .unit .fail⟩⟩

-- The failure in the untaken branch is not reachable; the sole reduct is terminal.
example : Step untakenFailure.val .unit ∧ (∀ N, ¬ Step .unit N) ∧
    untakenFailure ∉ reachabilityProblem.1 := by
  refine ⟨Step.ctx .hole HeadStep.iteTrue, fun _ h => unit_cannot_step h, ?_⟩
  intro h
  have hsteps : Steps untakenFailure.val .fail := (reachabilityProblem.property untakenFailure).1 h
  rcases Relation.ReflTransGen.cases_head hsteps with heq | ⟨mid, first, rest⟩
  · change Expr.ite .tt .unit .fail = Expr.fail at heq
    cases heq
  · change Step (.ite .tt .unit .fail) mid at first
    have hmid := ite_true_step_target first
    subst mid
    rcases Relation.ReflTransGen.cases_head rest with heq | ⟨_, hstep, _⟩
    · cases heq
    · exact unit_cannot_step hstep

end Cslib.Languages.LambdaCalculus.BooleanPCF
