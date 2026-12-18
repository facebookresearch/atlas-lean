/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.InformationFlow.UniversalLabelling
import Mathlib.Order.BooleanAlgebra.Basic

/-!
Tests for the universal-labelling semantics over the two-point lattice `Bool` (`false` public,
`true` secret), with unit constants: a write to a public cell succeeds under a public program
counter and stops with the no-sensitive-upgrade error under a secret one, the error propagates,
results under a secret program counter are secret, a free variable is stuck, and the diverging
application `(λx. x x) (λx. x x)` has no outcome, because the evaluation relation is the least
one satisfying the rules.
-/

namespace Cslib.Security.InformationFlow.UniversalLabelling.Tests

open Cslib.Security.InformationFlow.UniversalLabelling

/-- The semantics under test. -/
private abbrev sem : Semantics Bool Unit := universalLabellingSemantics Bool Unit

private theorem eval_var_iff {σ : Store Bool Unit} {θ : Env Bool Unit} {x : Nat} {pc : Bool}
    {o : Outcome Bool Unit} :
    sem.eval σ θ (.var x) pc o ↔ ∃ v, θ x = some v ∧ o = .success σ (v.joinLabel pc) := by
  rw [sem.rules]
  constructor
  · rintro ⟨⟩
    exact ⟨_, ‹_›, rfl⟩
  · rintro ⟨v, hx, rfl⟩
    exact .var σ θ pc x v hx

private theorem eval_const_iff {σ : Store Bool Unit} {θ : Env Bool Unit} {c : Unit} {pc : Bool}
    {o : Outcome Bool Unit} :
    sem.eval σ θ (.const c) pc o ↔ o = .success σ (.const c pc) := by
  rw [sem.rules]
  constructor
  · rintro ⟨⟩
    rfl
  · rintro rfl
    exact .const σ θ pc c

private theorem eval_lam_iff {σ : Store Bool Unit} {θ : Env Bool Unit} {x : Nat}
    {e : Expr Bool Unit} {pc : Bool} {o : Outcome Bool Unit} :
    sem.eval σ θ (.lam x e) pc o ↔ o = .success σ (.closure x e θ pc) := by
  rw [sem.rules]
  constructor
  · rintro ⟨⟩
    rfl
  · rintro rfl
    exact .lam σ θ pc x e

/-! ### Writing to a public cell -/

/-- Variable `0` holds the public address `0`. -/
private def θ₀ : Env Bool Unit := Function.update (fun _ => none) 0 (some (.address 0 false))

/-- Address `0` holds a public constant. -/
private def σ₀ : Store Bool Unit := Function.update (fun _ => none) 0 (some (.const () false))

/-- The write `x₀ := ()`. -/
private def write : Expr Bool Unit := .assign (.var 0) (.const ())

/-- Under a public program counter the write succeeds and returns the written constant. -/
example : sem.eval σ₀ θ₀ write false
    (.success (Function.update σ₀ 0 (some (.const () false))) (.const () false)) :=
  (sem.rules _ _ _ _ _).2 <| .assign σ₀ σ₀ σ₀ θ₀ false false (.var 0) (.const ()) 0
    (.const () false) (.const () false)
    ((sem.rules _ _ _ _ _).2 (.var σ₀ θ₀ false 0 (.address 0 false) rfl)) le_rfl
    ((sem.rules _ _ _ _ _).2 (.const σ₀ θ₀ false ())) rfl le_rfl

/-- Under a secret program counter the address is secret, the cell is public, and the
no-sensitive-upgrade check stops the write with an error. -/
example : sem.eval σ₀ θ₀ write true .error :=
  (sem.rules _ _ _ _ _).2 <| .sensitiveUpgrade σ₀ σ₀ σ₀ θ₀ true true (.var 0) (.const ()) 0
    (.const () true) (.const () false)
    ((sem.rules _ _ _ _ _).2 (.var σ₀ θ₀ true 0 (.address 0 false) rfl)) le_rfl
    ((sem.rules _ _ _ _ _).2 (.const σ₀ θ₀ true ())) rfl (by decide)

/-- The error propagates through an enclosing labelling. -/
example : sem.eval σ₀ θ₀ (.label false write) true .error :=
  (sem.rules _ _ _ _ _).2 <| .labelError σ₀ θ₀ true false write <|
    (sem.rules _ _ _ _ _).2 <| .sensitiveUpgrade σ₀ σ₀ σ₀ θ₀ true true (.var 0) (.const ()) 0
      (.const () true) (.const () false)
      ((sem.rules _ _ _ _ _).2 (.var σ₀ θ₀ true 0 (.address 0 false) rfl)) le_rfl
      ((sem.rules _ _ _ _ _).2 (.const σ₀ θ₀ true ())) rfl (by decide)

/-- Under a secret program counter the write has no successful outcome. -/
example (σ' : Store Bool Unit) (v : Value Bool Unit) :
    ¬ sem.eval σ₀ θ₀ write true (.success σ' v) := by
  intro h
  rw [sem.rules] at h
  cases h with
  | assign σ₁ σ₂ θ pc k e₁ e₂ a v old h₁ hpc h₂ hcell hnsu =>
    obtain ⟨v₁, hv₁, ho₁⟩ := eval_var_iff.1 h₁
    simp only [θ₀, Function.update_self, Option.some.injEq] at hv₁
    subst hv₁
    simp only [Value.joinLabel, Outcome.success.injEq, Value.address.injEq] at ho₁
    obtain ⟨rfl, rfl, rfl⟩ := ho₁
    obtain ho₂ := eval_const_iff.1 h₂
    simp only [Outcome.success.injEq] at ho₂
    obtain ⟨rfl, rfl⟩ := ho₂
    simp only [σ₀, Function.update_self, Option.some.injEq] at hcell
    subst hcell
    exact absurd hnsu (by decide)

/-- Every successful result under a secret program counter is secret. -/
example (σ σ' : Store Bool Unit) (θ : Env Bool Unit) (e : Expr Bool Unit) (v : Value Bool Unit)
    (h : sem.eval σ θ e true (.success σ' v)) : v.label = true :=
  top_le_iff.1 (sem.resultLabel σ θ e true σ' v h)

/-- A free variable is stuck: it has no outcome at all. -/
example (σ : Store Bool Unit) (pc : Bool) (o : Outcome Bool Unit) :
    ¬ sem.eval σ (fun _ => none) (.var 0) pc o := by
  rintro h
  obtain ⟨_, hx, _⟩ := eval_var_iff.1 h
  exact nomatch hx

/-! ### A diverging application has no outcome

In `(λx. x x) (λx. x x)`, the body `x x` is evaluated again and again in environments that bind
`x` to a closure of `λx. x x`. The relation of judgements that are derivable and are not such
an evaluation of `x x` is closed under the rules, so by leastness no evaluation of `x x` in such
an environment is derivable. -/

/-- The self-application `x x`, where `x` is variable `0`. -/
private abbrev selfApp : Expr Bool Unit := .app (.var 0) (.var 0)

/-- Derivable judgements that do not evaluate `x x` with `x` bound to a closure of `λx. x x`. -/
private abbrev NoSelfApp : Evaluation Bool Unit := fun σ θ e pc o =>
  sem.eval σ θ e pc o ∧ (e = selfApp → ∀ θ₁ k, θ 0 = some (.closure 0 selfApp θ₁ k) → False)

private theorem noSelfApp_closed (σ : Store Bool Unit) (θ : Env Bool Unit) (e : Expr Bool Unit)
    (pc : Bool) (o : Outcome Bool Unit) (hstep : EvaluationStep NoSelfApp σ θ e pc o) :
    NoSelfApp σ θ e pc o := by
  have hmono : EvaluationStep NoSelfApp ≤ EvaluationStep sem.eval :=
    EvaluationStep.monotone fun _ _ _ _ _ h => h.1
  refine ⟨(sem.rules σ θ e pc o).2 (hmono σ θ e pc o hstep), ?_⟩
  rintro rfl θ₁ k hθ
  cases hstep with
  | app σ₁ σ₂ θ θ' pc k' e₁ e₂ body x v o h₁ h₂ hbody =>
    obtain ⟨v₁, hv₁, ho₁⟩ := eval_var_iff.1 h₁.1
    rw [hθ, Option.some.injEq] at hv₁
    subst hv₁
    simp only [Value.joinLabel, Outcome.success.injEq, Value.closure.injEq] at ho₁
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ho₁
    obtain ⟨v₂, hv₂, ho₂⟩ := eval_var_iff.1 h₂.1
    rw [hθ, Option.some.injEq] at hv₂
    subst hv₂
    simp only [Outcome.success.injEq] at ho₂
    obtain ⟨rfl, rfl⟩ := ho₂
    exact hbody.2 rfl θ' (k ⊔ pc) (by simp [Value.joinLabel])
  | appFnError θ pc e₁ e₂ he =>
    obtain ⟨_, _, ho⟩ := eval_var_iff.1 he.1
    exact nomatch ho
  | appArgError σ₁ θ θ' pc k' e₁ e₂ body x h₁ h₂ =>
    obtain ⟨_, _, ho⟩ := eval_var_iff.1 h₂.1
    exact nomatch ho

/-- The diverging application `(λx. x x) (λx. x x)` has no outcome, in any store and
environment and under any program counter. -/
example (σ : Store Bool Unit) (θ : Env Bool Unit) (pc : Bool) (o : Outcome Bool Unit) :
    ¬ sem.eval σ θ (.app (.lam 0 selfApp) (.lam 0 selfApp)) pc o := by
  intro h
  rw [sem.rules] at h
  cases h with
  | app σ₁ σ₂ θ θ' pc k e₁ e₂ body x v o h₁ h₂ hbody =>
    have ho₁ := eval_lam_iff.1 h₁
    simp only [Outcome.success.injEq, Value.closure.injEq] at ho₁
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ho₁
    have ho₂ := eval_lam_iff.1 h₂
    simp only [Outcome.success.injEq] at ho₂
    obtain ⟨rfl, rfl⟩ := ho₂
    exact (sem.least NoSelfApp noSelfApp_closed _ _ _ _ _ hbody).2 rfl θ' k (by simp)
  | appFnError θ pc e₁ e₂ he => exact nomatch eval_lam_iff.1 he
  | appArgError σ₁ θ θ' pc k e₁ e₂ body x h₁ h₂ => exact nomatch eval_lam_iff.1 h₂

end Cslib.Security.InformationFlow.UniversalLabelling.Tests
