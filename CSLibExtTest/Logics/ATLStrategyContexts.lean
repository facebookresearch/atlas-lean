/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.ATLStrategyContexts

namespace Cslib.Logic.ATLStrategyContexts.Tests

-- Both agents influence the next state. The second agent cannot play true at state true.
private def game : Game Bool Bool Bool Bool where
  model := ⟨⟨false⟩, fun _ _ => True, (· = ·)⟩
  countableStates := inferInstance
  total s := ⟨s, trivial⟩
  finiteAgents := inferInstance
  nonemptyMoves := ⟨false⟩
  available s a := {m | s = true ∧ a = true → m = false}
  hasMove _ _ := ⟨⟨false, fun _ => rfl⟩⟩
  step _ m := (m false).val || (m true).val
  step_rel _ _ := trivial

private def start : game.History := ⟨false, .start false⟩
private def revisit : game.History := ⟨false, .extend start.2 trivial⟩

private def stayOff (a : Bool) : game.Strategy a := fun _ => ⟨false, fun _ => rfl⟩
private def firstOn : game.Strategy false := fun _ => ⟨true, fun h => Bool.noConfusion h.2⟩
private def secondOn : game.Strategy true := fun h =>
  ⟨!h.1, fun hs => by simp [hs.1]⟩

private def prefersFresh : game.Strategy false := fun h =>
  ⟨(match h.2 with | .start _ => true | .extend _ _ => false),
    fun hh => Bool.noConfusion hh.2⟩

example : ¬Game.Strategy.IsMemoryless game prefersFresh := by
  intro h
  have he := h start revisit rfl
  change true = false at he
  contradiction

example : Game.Strategy.IsMemoryless game secondOn := by
  intro h k he
  exact congrArg Bool.not he

private def selectFirst : game.CoalitionStrategy ({false} : Set Bool) := fun a =>
  (show a.val = false from a.property).symm ▸ firstOn

private def selectFresh : game.CoalitionStrategy ({false} : Set Bool) := fun a =>
  (show a.val = false from a.property).symm ▸ prefersFresh

private def emptyStrategy : game.CoalitionStrategy (∅ : Set Bool) := fun a => a.property.elim
private def baseContext : game.Context := fun a =>
  if ha : a = true then some (ha.symm ▸ secondOn) else some (stayOff a)

-- Updating overwrites an existing binding; it neither resets the other binding nor revokes it.
example : baseContext.update selectFirst false = some firstOn := by
  rw [Game.Context.update_mem _ _ (Set.mem_singleton false)]
  rfl

example : baseContext.update selectFirst true = some secondOn := by
  rw [Game.Context.update_not_mem _ _ (by decide : true ∉ ({false} : Set Bool))]
  rfl

example : (baseContext.revoke ({true} : Set Bool)) false = some (stayOff false) := by
  rw [Game.Context.revoke_not_mem _ (by decide : false ∉ ({true} : Set Bool))]
  rfl

example : (baseContext.revoke ({true} : Set Bool)) true = none := by
  exact Game.Context.revoke_mem _ (Set.mem_singleton true)

example : StrategyMode.unrestricted.Allows selectFresh := trivial

example : ¬StrategyMode.memoryless.Allows selectFresh := by
  intro h
  have hm := h ⟨false, Set.mem_singleton false⟩
  have he := hm start revisit rfl
  change true = false at he
  contradiction

-- Outgoing relation edges alone are not enough: the legal moves must also agree with context.
private def allOff : game.Continuation start where
  states := ⟨fun _ => false⟩
  starts := rfl
  edge _ := trivial

private def bothOff : game.Context := fun a => some (stayOff a)

example : allOff.IsOutcome bothOff := by
  intro i
  refine ⟨fun a => stayOff a (allOff.historyAt i), ?_, rfl⟩
  intro a f he
  obtain rfl := Option.some.inj he
  rfl

private theorem all_off_unbound : allOff.IsOutcome (Game.Context.empty : game.Context) := by
  intro i
  refine ⟨fun a => stayOff a (allOff.historyAt i), ?_, rfl⟩
  intro a f h
  contradiction

private theorem next_true_if_first_on {h : game.History} {ρ : game.Continuation h}
    {F : game.Context} (hf : F false = some firstOn) (hout : ρ.IsOutcome F) (i : ℕ) :
    ρ.states (i + 1) = true := by
  obtain ⟨m, hm, hstep⟩ := hout i
  have hmove : (m false).val = true := hm false firstOn hf
  change ((m false).val || (m true).val) = ρ.states (i + 1) at hstep
  rw [hmove, Bool.true_or] at hstep
  exact hstep.symm

example : ¬allOff.IsOutcome (Game.Context.empty.update selectFirst) := by
  intro hout
  have hf : Game.Context.empty.update selectFirst false = some firstOn := by
    rw [Game.Context.update_mem _ _ (Set.mem_singleton false)]
    rfl
  have he := next_true_if_first_on hf hout 0
  change false = true at he
  contradiction

private def wantsTrue : PathFormula Bool Bool := .next (.state (.atom true))
private def noChoice : StateFormula Bool Bool := .choose ∅ wantsTrue

private theorem empty_update (F : game.Context) (f : game.CoalitionStrategy ∅) :
    F.update f = F := by
  funext a
  exact F.update_not_mem f (Set.notMem_empty a)

-- Quantifying over the empty coalition still requires every outcome, not merely a favorable one.
example : ¬noChoice.SatisfiesAt .unrestricted start Game.Context.empty := by
  simp only [noChoice, wantsTrue, StateFormula.SatisfiesAt, PathFormula.SatisfiesAt]
  rintro ⟨f, _, hall⟩
  have h := hall allOff ((empty_update _ f).symm ▸ all_off_unbound)
  change false = true at h
  contradiction

-- The selected strategy persists both past a temporal move and through an inner choice.
example : StateFormula.SatisfiesAt .memoryless
    (.choose {false} (.next (.state noChoice))) start Game.Context.empty := by
  simp only [noChoice, wantsTrue, StateFormula.SatisfiesAt, PathFormula.SatisfiesAt]
  refine ⟨selectFirst, ?_, fun _ _ => ⟨emptyStrategy, ?_, fun q hout => ?_⟩⟩
  · intro a
    obtain ⟨a, ha⟩ := a
    change a = false at ha
    subst a
    exact fun _ _ _ => rfl
  · intro a
    exact a.property.elim
  · rw [empty_update] at hout
    have hf : Game.Context.empty.update selectFirst false = some firstOn := by
      rw [Game.Context.update_mem _ _ (Set.mem_singleton false)]
      rfl
    exact next_true_if_first_on hf hout 0

-- Revoking the controller before an inner choice permits the unfavorable continuation again.
example : ¬StateFormula.SatisfiesAt .unrestricted (.revoke {false} noChoice) start
    (Game.Context.empty.update selectFirst) := by
  simp only [noChoice, wantsTrue, StateFormula.SatisfiesAt, PathFormula.SatisfiesAt]
  rintro ⟨f, _, hall⟩
  have hr : (Game.Context.empty.update selectFirst).revoke ({false} : Set Bool) =
      Game.Context.empty := by
    rw [Game.Context.revoke_update]
    funext a
    by_cases ha : a ∈ ({false} : Set Bool)
    · rw [Game.Context.revoke_mem _ ha]; rfl
    · rw [Game.Context.revoke_not_mem _ ha]
  rw [empty_update, hr] at hall
  have h := hall allOff all_off_unbound
  change false = true at h
  contradiction

-- The restricted grammar admits next or until on state operands, not arbitrary path nesting.
example : noChoice.InATL := by
  simp [noChoice, wantsTrue, StateFormula.InATL, PathFormula.InATL]

example : ¬StateFormula.InATL
    (.choose (∅ : Set Bool) (.next (.next (.state (.atom true))))) := by
  simp [StateFormula.InATL, PathFormula.InATL]

example : PathFormula.InATL (.not (.until (.state (.atom true))
    (.state (.atom false))) : PathFormula Bool Bool) := by
  simp [StateFormula.InATL, PathFormula.InATL]

-- The legal move type records agent- and state-dependent restrictions.
example : true ∉ game.available true true := by
  intro h
  have he : true = false := h ⟨rfl, rfl⟩
  contradiction

example : true ∈ game.available false true := by
  intro h
  exact Bool.noConfusion h.1

-- This continuation is available under the empty context too: the negative empty-coalition
-- example above does not follow because every path is unfavorable.
private def goesTrue : game.Continuation start where
  states := ⟨fun i => decide (i ≠ 0)⟩
  starts := rfl
  edge _ := trivial

private theorem goes_true_unbound : goesTrue.IsOutcome (Game.Context.empty : game.Context) := by
  intro i
  refine ⟨fun a => if ha : a = false then ha.symm ▸ firstOn (goesTrue.historyAt i)
    else stayOff a (goesTrue.historyAt i), ?_, ?_⟩
  · intro a f h
    contradiction
  · change (true || false) = decide (i + 1 ≠ 0)
    simp

example : wantsTrue.SatisfiesAt .unrestricted goesTrue 0 Game.Context.empty := by
  simp only [wantsTrue, PathFormula.SatisfiesAt, StateFormula.SatisfiesAt]
  rfl

-- The atom used to translate `top` is false at position zero, but the next state is true.
example : (PathFormula.ofLTL true (.and .top (.next (.atom true)))).SatisfiesAt
    .unrestricted goesTrue 0 Game.Context.empty := by
  simp only [PathFormula.ofLTL, PathFormula.SatisfiesAt, StateFormula.SatisfiesAt, not_or, not_not]
  exact ⟨fun h => h.1 h.2, rfl⟩

-- On the constant-false continuation the left conjunct is still true, but the next atom fails.
example : ¬(PathFormula.ofLTL true (.and .top (.next (.atom true)))).SatisfiesAt
    .unrestricted allOff 0 Game.Context.empty := by
  simp only [PathFormula.ofLTL, PathFormula.SatisfiesAt, StateFormula.SatisfiesAt, not_or, not_not]
  exact fun h => Bool.noConfusion h.2

-- A choice made at a repeated state must still receive the history before the choice.
private def afterRevisit : game.Continuation revisit where
  states := ⟨fun _ => false⟩
  starts := rfl
  edge _ := trivial

private theorem prefers_off_after_revisit (i : ℕ) :
    (prefersFresh (afterRevisit.historyAt i)).val = false := by
  cases i with
  | zero => rw [Game.Continuation.historyAt_zero]; rfl
  | succ i => rfl

example : afterRevisit.IsOutcome (Game.Context.empty.update selectFresh) := by
  intro i
  refine ⟨fun a => stayOff a (afterRevisit.historyAt i), ?_, rfl⟩
  intro a f hf
  cases a with
  | false =>
    rw [Game.Context.update_mem _ _ (Set.mem_singleton false)] at hf
    have he : prefersFresh = f := Option.some.inj hf
    subst f
    exact (prefers_off_after_revisit i).symm
  | true =>
    rw [Game.Context.update_not_mem _ _ (by decide : true ∉ ({false} : Set Bool))] at hf
    contradiction

-- Until can wait one step and can use the current point without using the left operand.
example : PathFormula.SatisfiesAt .unrestricted
    (.until (.state (.atom false)) (.state (.atom true))) goesTrue 0 Game.Context.empty := by
  simp only [PathFormula.SatisfiesAt, StateFormula.SatisfiesAt]
  refine ⟨1, rfl, fun k hk => ?_⟩
  have he : k = 0 := by omega
  subst k
  rfl

example : PathFormula.SatisfiesAt .unrestricted
    (.until (.state (.atom true)) (.state (.atom false))) allOff 0 Game.Context.empty := by
  simp only [PathFormula.SatisfiesAt, StateFormula.SatisfiesAt]
  exact ⟨0, rfl, fun k hk => (Nat.not_lt_zero k hk).elim⟩

-- A formula naming only one agent may be satisfied in a game with more agents.
example : StateFormula.Satisfiable.{0, 0, 0, 0} .unrestricted
    (.atom true : StateFormula Bool Unit) := by
  let f : Unit ↪ Bool := ⟨fun _ => false, fun {_ _} _ => Subsingleton.elim _ _⟩
  refine ⟨Bool, Bool, Bool, f, game, true, ?_⟩
  simp only [StateFormula.mapAgents, StateFormula.SatisfiesAt]
  rfl

-- The controller's move restricts the outcomes of this choice itself.
example : StateFormula.SatisfiesAt .unrestricted (.choose {false} wantsTrue) start
    Game.Context.empty := by
  simp only [wantsTrue, StateFormula.SatisfiesAt, PathFormula.SatisfiesAt]
  refine ⟨selectFirst, trivial, fun _ hout => ?_⟩
  have h := Game.Context.update_mem (Game.Context.empty : game.Context) selectFirst
    (Set.mem_singleton false)
  exact next_true_if_first_on h hout 0

-- Negation is allowed only on restricted paths; state and disjunction are not path forms.
example : ¬PathFormula.InATL (.not (.next wantsTrue)) := by
  simp [wantsTrue, PathFormula.InATL]

example : ¬PathFormula.InATL (.state (.atom false) : PathFormula Bool Bool) := by
  simp [PathFormula.InATL]

example : ¬PathFormula.InATL (.or wantsTrue wantsTrue) := by
  simp [PathFormula.InATL]

example : ¬StateFormula.InATL (.choose (∅ : Set Bool)
    (.until (.state (.atom false)) (.state (.choose ∅ (.next wantsTrue))))) := by
  simp [wantsTrue, StateFormula.InATL, PathFormula.InATL]

-- Both the choosing and forgetting coalitions are renamed inside an embedded state formula.
private def toTrue : Unit ↪ Bool := ⟨fun _ => true, fun _ _ _ => Subsingleton.elim _ _⟩

example : StateFormula.mapAgents toTrue
    (.choose {()} (.next (.state (.revoke {()} (.atom true))))) =
      .choose {true} (.next (.state (.revoke {true} (.atom true)))) := by
  simp only [StateFormula.mapAgents, PathFormula.mapAgents, Set.image_singleton]
  rfl

-- At true the legal second move is false, so the first agent controls the successor.
private def topHistory : game.History := ⟨true, .start true⟩

private theorem step_at_true {s : Bool} (hs : s = true)
    (m : (a : Bool) → game.available s a) : game.step s m = (m false).val := by
  have hoff : (m true).val = false := (m true).property ⟨hs, rfl⟩
  change ((m false).val || (m true).val) = (m false).val
  rw [hoff, Bool.or_false]

private def pathAnd (φ ψ : PathFormula Bool Bool) : PathFormula Bool Bool :=
  .not (.or (.not φ) (.not ψ))

private def staysThenLeaves : StateFormula Bool Bool :=
  .choose {false} (pathAnd wantsTrue (.next (.next (.state (.atom false)))))

-- At the same state a strategy can first stay and then leave, but not if memoryless.
example : staysThenLeaves.SatisfiesAt .unrestricted topHistory Game.Context.empty := by
  simp only [staysThenLeaves, pathAnd, wantsTrue, StateFormula.SatisfiesAt,
    PathFormula.SatisfiesAt, not_or, not_not]
  refine ⟨selectFresh, trivial, fun ρ hout => ?_⟩
  have hbind : Game.Context.empty.update selectFresh false = some prefersFresh := by
    rw [Game.Context.update_mem _ _ (Set.mem_singleton false)]
    rfl
  obtain ⟨m0, hm0, hs0⟩ := hout 0
  obtain ⟨m1, hm1, hs1⟩ := hout 1
  have hm : (m0 false).val = true := by
    rw [hm0 false prefersFresh hbind, Game.Continuation.historyAt_zero]
    rfl
  have h1 : ρ.states 1 = true := hs0.symm.trans ((step_at_true ρ.starts m0).trans hm)
  have h2 : ρ.states 2 = false :=
    hs1.symm.trans ((step_at_true h1 m1).trans (hm1 false prefersFresh hbind))
  exact ⟨h1, h2⟩

private theorem not_memoryless_switch :
    ¬staysThenLeaves.SatisfiesAt .memoryless topHistory Game.Context.empty := by
  simp only [staysThenLeaves, pathAnd, wantsTrue, StateFormula.SatisfiesAt,
    PathFormula.SatisfiesAt, not_or, not_not]
  rintro ⟨f, hmem, hall⟩
  obtain ⟨ρ, hρ⟩ := (Game.Context.empty.update f).exists_outcome topHistory
  have hbind := Game.Context.update_mem (Game.Context.empty : game.Context) f
    (Set.mem_singleton false)
  obtain ⟨ht, hf⟩ := hall ρ hρ
  change ρ.states 1 = true at ht
  change ρ.states 2 = false at hf
  obtain ⟨m0, hm0, hs0⟩ := hρ 0
  obtain ⟨m1, hm1, hs1⟩ := hρ 1
  have he := hmem ⟨false, Set.mem_singleton false⟩ (ρ.historyAt 0) (ρ.historyAt 1)
    (ρ.starts.trans ht.symm)
  have same := (hm0 false _ hbind).trans (he.trans (hm1 false _ hbind).symm)
  have hh := hs0.symm.trans ((step_at_true ρ.starts m0).trans
    (same.trans ((step_at_true ht m1).symm.trans hs1)))
  exact Bool.noConfusion (ht.symm.trans (hh.trans hf))

example : ¬staysThenLeaves.SatisfiesAt .memoryless topHistory Game.Context.empty :=
  not_memoryless_switch

example : ¬StateFormula.SatisfiesAt .memoryless (.choose ∅ (.state staysThenLeaves))
    topHistory Game.Context.empty := by
  simp only [StateFormula.SatisfiesAt, PathFormula.SatisfiesAt]
  rintro ⟨f, _, hall⟩
  obtain ⟨ρ, hρ⟩ := (Game.Context.empty.update f).exists_outcome topHistory
  have hc := hall ρ hρ
  rw [Game.Continuation.historyAt_zero, empty_update] at hc
  exact not_memoryless_switch hc

-- The return to the same state after two transitions must not trim the history to the last edge.
private def trackLength : {s : Bool} → game.Track s → ℕ
  | _, .start _ => 0
  | _, .extend previous _ => trackLength previous + 1

private def twoSteps : game.Strategy false := fun h =>
  ⟨decide (trackLength h.2 < 2), fun hs => Bool.noConfusion hs.2⟩

private def selectTwo : game.CoalitionStrategy ({false} : Set Bool) := fun a =>
  (show a.val = false from a.property).symm ▸ twoSteps

example : StateFormula.SatisfiesAt .unrestricted
    (.choose {false} (pathAnd wantsTrue (.next (pathAnd wantsTrue
      (.next (.next (.state (.atom false)))))))) topHistory Game.Context.empty := by
  simp only [pathAnd, wantsTrue, StateFormula.SatisfiesAt, PathFormula.SatisfiesAt, not_or, not_not]
  refine ⟨selectTwo, trivial, fun ρ hout => ?_⟩
  have hbind : Game.Context.empty.update selectTwo false = some twoSteps := by
    rw [Game.Context.update_mem _ _ (Set.mem_singleton false)]
    rfl
  have hd : trackLength (ρ.historyAt 0).2 = 0 :=
    congrArg (fun h : game.History => trackLength h.2) ρ.historyAt_zero
  obtain ⟨m0, hm0, hs0⟩ := hout 0
  obtain ⟨m1, hm1, hs1⟩ := hout 1
  obtain ⟨m2, hm2, hs2⟩ := hout 2
  have hmove0 : (m0 false).val = true := by
    rw [hm0 false twoSteps hbind]
    change decide (trackLength (ρ.historyAt 0).2 < 2) = true
    rw [hd]
    rfl
  have hmove1 : (m1 false).val = true := by
    rw [hm1 false twoSteps hbind]
    change decide (trackLength (ρ.historyAt 0).2 + 1 < 2) = true
    rw [hd]
    rfl
  have hmove2 : (m2 false).val = false := by
    rw [hm2 false twoSteps hbind]
    change decide (trackLength (ρ.historyAt 0).2 + 1 + 1 < 2) = false
    rw [hd]
    rfl
  have h1 : ρ.states 1 = true := hs0.symm.trans ((step_at_true ρ.starts m0).trans hmove0)
  have h2 : ρ.states 2 = true := hs1.symm.trans ((step_at_true h1 m1).trans hmove1)
  have h3 : ρ.states 3 = false := hs2.symm.trans ((step_at_true h2 m2).trans hmove2)
  exact ⟨h1, h2, h3⟩

-- The controlling agent may change with the state; it need not be the same everywhere.
private def turnGame : Game Bool Bool Bool Bool where
  model := game.model
  countableStates := inferInstance
  total := game.total
  finiteAgents := inferInstance
  nonemptyMoves := ⟨false⟩
  available _ _ := Set.univ
  hasMove _ _ := ⟨⟨false, trivial⟩⟩
  step s m := (m s).val
  step_rel _ _ := trivial

example : turnGame.IsTurnBased := ⟨id, fun _ _ _ h => congrArg Subtype.val h⟩

example : ¬game.IsTurnBased := by
  rintro ⟨owner, h⟩
  let quiet (a : Bool) : game.available false a := ⟨false, fun _ => rfl⟩
  let other (a : Bool) : game.available false a :=
    ⟨a != owner false, fun hs => Bool.noConfusion hs.1⟩
  have he := h false quiet other (Subtype.ext (by simp [quiet, other]))
  change (false || false) = ((false != owner false) || (true != owner false)) at he
  cases ho : owner false <;> simp [ho] at he

private def noForcedNext : StateFormula Bool Empty :=
  .not (.or (.choose ∅ (.next (.state (.atom true))))
    (.choose ∅ (.next (.state (.not (.atom true))))))

-- The formula type has no agents but the model must allow opposite next states.
example : StateFormula.Satisfiable.{0, 0, 0, 0} .unrestricted noForcedNext := by
  refine ⟨Bool, Bool, Bool, ⟨Empty.elim, fun e => e.elim⟩, game, false, ?_⟩
  simp only [noForcedNext, StateFormula.mapAgents, PathFormula.mapAgents, Set.image_empty,
    StateFormula.SatisfiesAt, PathFormula.SatisfiesAt, not_or, not_exists, not_and]
  constructor
  · intro f _ hall
    have bad := hall allOff ((empty_update _ f).symm ▸ all_off_unbound)
    exact Bool.noConfusion bad
  · intro f _ hall
    exact hall goesTrue ((empty_update _ f).symm ▸ goes_true_unbound) rfl

end Cslib.Logic.ATLStrategyContexts.Tests
