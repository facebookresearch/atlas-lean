/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.StrategyLogic

/-!
# Strategy logic tests

A one-agent game lets a strategy choose the next truth value. In particular, a strategy that
chooses differently at the same state on its first and second visits tests translation of
history-dependent strategies, not merely positional action choice.
-/

namespace Cslib.Logic.StrategyLogicTests

open StrategyLogic

private def game : ConcurrentGame Unit Unit Bool Bool where
  finiteAtoms := inferInstance
  nonemptyAtoms := inferInstance
  finiteAgents := inferInstance
  nonemptyAgents := inferInstance
  countableActions := inferInstance
  nonemptyActions := inferInstance
  countableStates := inferInstance
  initial := false
  labels b := if b then Set.univ else ∅
  step _ moves := moves ()

private abbrev F := Formula Unit Unit Bool

private def flag : F := .atom ()

private theorem eval_flag {s : Bool} (χ : Assignment game s Bool) : flag.eval χ ↔ s = true := by
  cases s <;> simp [flag, Formula.eval, game]

private def rememberVisit : game.Strategy false := fun h => decide (0 < h.2.steps)

private def agents (f : game.Strategy false) : Assignment game false Bool
  | .inl _ => some f
  | .inr _ => none

private theorem supplies (f : game.Strategy false) : (agents f).HasProfile (fun _ => f) :=
  fun _ => rfl

example : (ConcurrentGame.play fun (_ : Unit) => rememberVisit) 0 = false := rfl
example : (ConcurrentGame.play fun (_ : Unit) => rememberVisit) 1 = false := rfl
example : (ConcurrentGame.play fun (_ : Unit) => rememberVisit) 2 = true := rfl

-- All agents become free under a temporal operator, even an operator on truth.
example : Sum.inl () ∈ (Formula.next .top : F).free := by
  exact Or.inl ⟨(), rfl⟩

-- A vacuous agent binder does not introduce its variable; an active one does.
example : Formula.IsSentence (.bind () false flag) := by
  simp [Formula.IsSentence, Formula.free, flag]

example : Sum.inr false ∈ (Formula.bind () false (.next flag)).free := by
  have ha : Sum.inl () ∈ (Formula.next flag).free := Or.inl ⟨(), rfl⟩
  simp [Formula.free, flag] at ha ⊢

example : Formula.IsSentence (.someStrategy false (.bind () false (.next flag))) := by
  ext x
  cases x with
  | inl a => cases a; simp [Formula.free, flag]
  | inr x => cases x <;> simp [Formula.free, flag]

example : ¬ (Formula.not (.next flag)).Satisfies (Assignment.empty : Assignment game false Bool) :=
  by
    intro h
    obtain ⟨f, hf⟩ := h.1 (.inl ()) (Or.inl ⟨(), rfl⟩)
    cases hf

-- The second `next` sees the full history even though position one returns to the initial state.
example : (Formula.next (.next flag)).eval (agents rememberVisit) := by
  refine ⟨_, supplies rememberVisit, ?_⟩
  refine ⟨fun _ => rememberVisit.shift (ConcurrentGame.playPrefix (fun _ => rememberVisit) 1).2,
    fun _ => rfl, ?_⟩
  exact (eval_flag _).mpr rfl

example : ¬ (Formula.next flag).eval (agents rememberVisit) := by
  rintro ⟨p, hp, hw⟩
  have hp' := Assignment.profile_unique hp (supplies rememberVisit)
  subst p
  exact Bool.noConfusion ((eval_flag _).mp hw)

-- Until may witness the current position; release still requires its right side there.
example : (Formula.until (.not .top) (.not flag)).eval (agents rememberVisit) := by
  refine ⟨_, supplies rememberVisit, 0, ?_, ?_⟩
  · intro h
    exact Bool.noConfusion ((eval_flag _).mp h)
  · exact fun j hj => (Nat.not_lt_zero j hj).elim

example : ¬ (Formula.release .top flag).eval (agents rememberVisit) := by
  rintro ⟨p, hp, h⟩
  have h' := Assignment.profile_unique hp (supplies rememberVisit)
  subst p
  rcases h 0 with hbad | ⟨j, hj, _⟩
  · exact Bool.noConfusion ((eval_flag _).mp hbad)
  · exact Nat.not_lt_zero j hj

private def boundFlag : F := .bind () false (.next flag)

private theorem eval_boundFlag (χ : Assignment game false Bool) (f : game.Strategy false)
    (hf : χ (.inr false) = some f) : boundFlag.eval χ ↔ f ⟨false, .singleton⟩ = true := by
  have ha : Sum.inl () ∈ (Formula.next flag).free := Or.inl ⟨(), rfl⟩
  have hp : (χ.set (.inl ()) f).HasProfile (fun _ => f) := by
    rintro ⟨⟩
    exact χ.set_self _ _
  rw [boundFlag, Formula.eval, ite_eq_left ha]
  constructor
  · rintro ⟨g, hg, h⟩
    have heq := Option.some.inj (hf.symm.trans hg)
    subst g
    exact (eval_flag _).mp ((Assignment.exists_profile_iff hp).mp h)
  · intro h
    exact ⟨f, hf, (Assignment.exists_profile_iff hp).mpr ((eval_flag _).mpr h)⟩

-- Quantifying a variable provides the strategy that the binder passes to the agent.
example : (Formula.someStrategy false boundFlag).eval
    (Assignment.empty : Assignment game false Bool) := by
  let f : game.Strategy false := fun _ => true
  refine ⟨f, (eval_boundFlag _ f (Assignment.set_self _ _ _)).mpr rfl⟩

example : ¬ (Formula.allStrategies false boundFlag).eval
    (Assignment.empty : Assignment game false Bool) := by
  intro h
  let f : game.Strategy false := fun _ => false
  exact Bool.noConfusion ((eval_boundFlag _ f (Assignment.set_self _ _ _)).mp (h f))

-- The imported LTL formula and the translated strategy formula see the same delayed truth.
example : (Formula.ofLTL (.next (.next (.atom ())))).Satisfies (agents rememberVisit) := by
  apply (Formula.satisfies_ofLTL _ _ _ (supplies rememberVisit)).mpr
  change () ∈ game.labels true
  simp [game]

end Cslib.Logic.StrategyLogicTests
