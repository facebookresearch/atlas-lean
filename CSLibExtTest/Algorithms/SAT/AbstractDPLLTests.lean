/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.AbstractDPLL.Derivation

/-!
# Tests for Abstract DPLL

The two clauses `p ∨ q` and `p ∨ ¬q` force `p` regardless of `q`. Deciding `¬p` and then `q`
makes the second clause false. The solver can jump over both decisions and propagate `p`,
or backtrack chronologically and propagate `¬q` after the retained decision `¬p`.
-/

namespace Cslib.Algorithms.SAT.AbstractDPLL.Tests

open Cslib.Logic.LegacyPL

private def p : Nat × Bool := (0, true)
private def np : Nat × Bool := (0, false)
private def q : Nat × Bool := (1, true)
private def nq : Nat × Bool := (1, false)
private def binary : Finset CNFClause := {[p, q], [p, nq]}
private def pUnit : Finset CNFClause := {[p]}
private def pThenQ : Finset CNFClause := {[p], [np, q]}

private def pPropagated : Trail := ⟨[(p, false)], by simp⟩
private def npDecided : Trail := ⟨[(np, true)], by simp⟩
private def pqPropagated : Trail := ⟨[(p, false), (q, false)], by
  intro a b ha hb hab
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [p, q]⟩
private def npqDecided : Trail := ⟨[(np, true), (q, true)], by
  intro a b ha hb hab
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [np, q]⟩
private def npThenNq : Trail := ⟨[(np, true), (nq, false)], by
  intro a b ha hb hab
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [np, nq]⟩

-- A unit clause forces `p`, without a decision. Then `¬p ∨ q` forces `q` at the second position.
private theorem unit_p : Step .basic (.active Trail.empty pThenQ) (.active pPropagated pThenQ) := by
  have hf : p.1 ∉ Trail.empty.entries.map (fun e ↦ e.1.1) := by simp
  have ht : Trail.empty.push p false hf = pPropagated := Trail.ext (by simp [pPropagated])
  rw [← ht]
  exact .unitPropagate (clause := [p]) (by simp [pThenQ]) (by simp)
    (Trail.falsifies_iff.mpr (by simp)) hf

private theorem unit_q : Step .basic (.active pPropagated pThenQ) (.active pqPropagated pThenQ) := by
  have hf : q.1 ∉ pPropagated.entries.map (fun e ↦ e.1.1) := by simp [pPropagated, p, q]
  have ht : pPropagated.push q false hf = pqPropagated := Trail.ext (by simp [pPropagated,
    pqPropagated])
  rw [← ht]
  exact .unitPropagate (clause := [np, q]) (by simp [pThenQ]) (by simp)
    (Trail.falsifies_iff.mpr (by simp [pPropagated, p, np, q])) hf

example : Reachable .basic pThenQ (.active pqPropagated pThenQ) :=
  ((reachable_initial .basic pThenQ).tail unit_p).tail unit_q

-- With only `p ∨ q` and no assignments, `q` is undefined, so `p` cannot propagate.
private theorem no_initial_propagation_from_binary_clause {source next : State}
    (h : Step .basic source next) (hs : source = .active Trail.empty ({[p, q]}))
    (ht : next = .active pPropagated ({[p, q]})) : False := by
  cases h with
  | @unitPropagate trail formula clause literal hc _ hfalse _ =>
    obtain ⟨he, hf⟩ := State.active.inj hs
    rw [hf] at hc
    have hclause := Finset.mem_singleton.mp hc
    have hentries := congrArg Trail.entries (State.active.inj ht).1
    have hliteral : literal = p := by simpa [he, pPropagated] using hentries
    rw [he, hclause, hliteral] at hfalse
    have hq := Trail.falsifies_iff.mp hfalse q (by simp [p, q])
    simp at hq
  | decide _ _ =>
    have he := congrArg Trail.entries (State.active.inj ht).1
    simp [(State.active.inj hs).1, pPropagated] at he
  | backjump hsplit _ _ _ _ _ _ _ =>
    have he := congrArg List.length hsplit
    simp [(State.active.inj hs).1] at he
  | _ => simp_all

example : ¬ Step .basic (.active Trail.empty ({[p, q]}))
    (.active pPropagated ({[p, q]})) :=
  fun h ↦ no_initial_propagation_from_binary_clause h rfl rfl

-- Only the positive polarity occurs in the database, but a negative decision is legal.
example : Step .basic (.active Trail.empty pUnit) (.active npDecided pUnit) := by
  have hf : np.1 ∉ Trail.empty.entries.map (fun e ↦ e.1.1) := by simp
  have ht : Trail.empty.push np true hf = npDecided := Trail.ext (by simp [npDecided])
  rw [← ht]
  exact .decide ⟨[p], by simp [pUnit], CNFClause.mem_vars.mpr ⟨true, by simp [np, p]⟩⟩ hf

-- An empty clause is already false, but only the decision-free trail admits Fail.
example : Step .basic (.active Trail.empty ({[]} : Finset CNFClause)) .fail :=
  .fail (clause := []) (by simp) (Trail.falsifies_iff.mpr (by simp)) (by simp)

private theorem no_fail_with_decision {source next : State} (h : Step .basic source next)
    (hs : source = .active npDecided ({[]} : Finset CNFClause)) (ht : next = .fail) : False := by
  cases h with
  | fail _ _ hno =>
    rw [(State.active.inj hs).1] at hno
    have hd := hno (np, true) (by simp [npDecided])
    simp at hd
  | _ => simp at ht

example : ¬ Step .basic (.active npDecided ({[]} : Finset CNFClause)) .fail :=
  fun h ↦ no_fail_with_decision h rfl rfl

-- An undefined literal is not a false literal.
example : ¬ Trail.empty.Falsifies [p] := by
  simp [Trail.falsifies_iff]

private theorem binary_entails_p : Entails binary [p] := entails_iff.mpr (by
  intro σ h
  have hpq := h [p, q] (by simp [binary])
  have hpnq := h [p, nq] (by simp [binary])
  rcases h0 : σ 0 with _ | (_ | _) <;> rcases h1 : σ 1 with _ | (_ | _) <;>
    simp_all [satisfiesClause_iff, p, q, nq])

private theorem binary_conflict : npqDecided.Falsifies [p, nq] :=
  Trail.falsifies_iff.mpr (by simp [npqDecided, p, nq, np, q])

-- Jump over both decisions using `[p]`, which is entailed but is not a current clause.
example : Step .basic (.active npqDecided binary) (.active pPropagated binary) := by
  have hf : p.1 ∉ Trail.empty.entries.map (fun e ↦ e.1.1) := by simp
  have ht : Trail.empty.push p false hf = pPropagated := Trail.ext (by simp [pPropagated])
  rw [← ht]
  exact .backjump (decision := np) (suffix := [(q, true)])
    (by simp [npqDecided]) (by simp [binary]) binary_conflict binary_entails_p (by simp)
    (Trail.falsifies_iff.mpr (by simp)) hf (Or.inl ⟨[p, q], by simp [binary],
      CNFClause.mem_vars.mpr ⟨true, by simp [p]⟩⟩)

-- With the full clause of negated decisions, the last decision is undone instead.
example : Step .basic (.active npqDecided binary) (.active npThenNq binary) := by
  have hf : q.1 ∉ npDecided.entries.map (fun e ↦ e.1.1) := by simp [npDecided, np, q]
  have ht : npDecided.push (q.1, !q.2) false hf = npThenNq :=
    Trail.ext (by simp [npDecided, npThenNq, q, nq])
  rw [← ht]
  refine Step.backtrack (decision := q) (suffix := []) (by simp [npqDecided, npDecided])
    (by simp) (by simp [binary]) binary_conflict (entails_iff.mpr ?_) hf
  intro σ hσ
  obtain ⟨l, hl, hsat⟩ := satisfiesClause_iff.mp (hσ [p, nq] (by simp [binary]))
  refine satisfiesClause_iff.mpr ⟨l, Trail.mem_decisionClause.mpr ?_, hsat⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> simp [p, np, q, nq, npqDecided]

private def npThenQ : Trail := ⟨[(np, true), (q, false)], by
  intro a b ha hb hab
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [np, q]⟩

-- Decide `¬p`, propagate `q`, then conflict on `p ∨ ¬q`. Chronological backtracking
-- discards both the decision and its propagation suffix and leaves just nondecision `p`.
example : Step .basic (.active npThenQ binary) (.active pPropagated binary) := by
  have hp : Step .basic (.active Trail.empty binary) (.active npDecided binary) := by
    have hf : np.1 ∉ Trail.empty.entries.map (fun e ↦ e.1.1) := by simp
    have ht : Trail.empty.push np true hf = npDecided := Trail.ext (by simp [npDecided])
    rw [← ht]
    exact .decide ⟨[p, q], by simp [binary], CNFClause.mem_vars.mpr ⟨true, by simp [np, p]⟩⟩ hf
  have hq : Step .basic (.active npDecided binary) (.active npThenQ binary) := by
    have hf : q.1 ∉ npDecided.entries.map (fun e ↦ e.1.1) := by simp [npDecided, np, q]
    have ht : npDecided.push q false hf = npThenQ := Trail.ext (by simp [npDecided, npThenQ])
    rw [← ht]
    exact .unitPropagate (clause := [p, q]) (by simp [binary]) (by simp)
      (Trail.falsifies_iff.mpr (by simp [npDecided, p, np, q])) hf
  have hreach := ((reachable_initial .basic binary).tail hp).tail hq
  have hfalse : npThenQ.Falsifies [p, nq] :=
    Trail.falsifies_iff.mpr (by simp [npThenQ, p, nq, np, q])
  obtain ⟨next, hentries, hstep⟩ := hreach.backtrack (kept := Trail.empty)
    (decision := np) (suffix := [(q, false)]) (by simp [npThenQ]) (by simp)
    (by simp [binary]) hfalse
  have hnext : next = pPropagated := Trail.ext (by simpa [pPropagated, p, np] using hentries)
  simpa only [hnext] using hstep

-- The negated decision is in the clause, but the negated propagated literal is not.
example : p ∈ npThenNq.decisionClause ∧ q ∉ npThenNq.decisionClause := by
  simp [Trail.mem_decisionClause, npThenNq, p, np, q, nq]

-- The initial propagation is level 0; each decision starts its new level.
example : pPropagated.decisionLevelAt 0 = 0 ∧ npqDecided.decisionLevelAt 0 = 1 ∧
    npqDecided.decisionLevelAt 1 = 2 ∧ npThenNq.decisionLevelAt 1 = 1 := by
  simp [Trail.decisionLevelAt_eq_length_filter, pPropagated, npqDecided, npThenNq]

private theorem learn_p : Step .learning (.active Trail.empty binary)
    (.active Trail.empty (insert [p] binary)) := by
  refine .learn (by decide) ?_ binary_entails_p
  intro x hx
  rw [CNFClause.mem_vars] at hx
  obtain ⟨b, hb⟩ := hx
  exact Or.inl ⟨[p, q], by simp [binary], CNFClause.mem_vars.mpr ⟨b, by simp_all⟩⟩

private theorem forget_p : Step .learning (.active Trail.empty (insert [p] binary))
    (.active Trail.empty binary) := .forget (by decide) binary_entails_p

example : Reachable .learning binary (.active Trail.empty binary) :=
  ((reachable_initial .learning binary).tail learn_p).tail forget_p

-- The empty partial assignment models the empty database but not `[p]`.
private theorem cannot_forget_unit {source next : State} (h : Step .learning source next)
    (hs : source = .active Trail.empty pUnit) (ht : next = .active Trail.empty ∅) : False := by
  cases h with
  | @forget trail formula clause _ hentails =>
    have hm : clause ∈ pUnit := by
      rw [← (State.active.inj hs).2]
      exact Finset.mem_insert_self _ _
    have hc : clause = [p] := Finset.mem_singleton.mp hm
    have hv := entails_iff.mp hentails (fun _ ↦ none) (by simp [(State.active.inj ht).2])
    simp [satisfiesClause_iff, hc, p] at hv
  | _ => simp_all [pUnit]

example : ¬ Step .learning (.active Trail.empty pUnit) (.active Trail.empty ∅) :=
  fun h ↦ cannot_forget_unit h rfl rfl

private def qUnit : Finset CNFClause := {[q]}

-- The partial model containing only `q` does not satisfy `p ∨ ¬p`.
private theorem qUnit_not_entails_excluded_middle : ¬ Entails qUnit [p, np] := by
  intro h
  let σ (x : Nat) : Option Bool := if x = 1 then some true else none
  have hsat := entails_iff.mp h σ (by simp [qUnit, satisfiesClause_iff, q, σ])
  simp [satisfiesClause_iff, p, np, σ] at hsat

private theorem cannot_forget_excluded_middle {source next : State} (h : Step .learning source next)
    (hs : source = .active Trail.empty (insert [p, np] qUnit))
    (ht : next = .active Trail.empty qUnit) : False := by
  have hn : [p, np] ∉ qUnit := by decide
  have hneq : insert [p, np] qUnit ≠ qUnit := by decide
  cases h with
  | @forget trail formula clause _ hentails =>
    have hf := (State.active.inj ht).2
    have hs' := (State.active.inj hs).2
    have hm : [p, np] ∈ insert clause qUnit := by rw [← hf, hs']; simp
    have hc : clause = [p, np] := ((Finset.mem_insert.mp hm).resolve_right hn).symm
    exact qUnit_not_entails_excluded_middle (by simpa only [hf, hc] using hentails)
  | @learn trail formula clause _ _ _ =>
    have hm : [p, np] ∈ insert clause formula := by rw [(State.active.inj hs).2]; simp
    exact hn ((State.active.inj ht).2 ▸ hm)
  | _ => simp_all

example : ¬ Step .learning (.active Trail.empty (insert [p, np] qUnit))
    (.active Trail.empty qUnit) := fun h ↦ cannot_forget_excluded_middle h rfl rfl

-- `[q, p]` is entailed by `[q]`; `p` is absent from the database but occurs on the trail.
example : Step .learning (.active pPropagated qUnit)
    (.active pPropagated (insert [q, p] qUnit)) := by
  refine .learn (by decide) ?_ (entails_iff.mpr ?_)
  · intro x hx
    obtain ⟨b, hb⟩ := CNFClause.mem_vars.mp hx
    rcases List.mem_cons.mp hb with he | he
    · exact Or.inl ⟨[q], by simp [qUnit], CNFClause.mem_vars.mpr ⟨b, by simpa using he⟩⟩
    · have h0 : x = 0 := congrArg Prod.fst (List.mem_singleton.mp he)
      simp [h0, pPropagated, p]
  · intro σ hσ
    obtain ⟨l, hl, hs⟩ := satisfiesClause_iff.mp (hσ [q] (by simp [qUnit]))
    exact satisfiesClause_iff.mpr ⟨l, List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hl)), hs⟩

-- The same entailed clause cannot be learned when `p` occurs in neither the database nor trail.
private theorem cannot_learn_fresh {source next : State} (h : Step .learning source next)
    (hs : source = .active Trail.empty qUnit)
    (ht : next = .active Trail.empty (insert [q, p] qUnit)) : False := by
  have hn : [q, p] ∉ qUnit := by decide
  have hneq : qUnit ≠ insert [q, p] qUnit := by decide
  cases h with
  | @learn trail formula clause _ hvars _ =>
    obtain ⟨he, hf⟩ := State.active.inj hs
    have ht' := (State.active.inj ht).2
    have hm : [q, p] ∈ insert clause qUnit := by rw [← hf, ht']; simp
    have hc : clause = [q, p] := ((Finset.mem_insert.mp hm).resolve_right hn).symm
    have hp := hvars 0 (CNFClause.mem_vars.mpr ⟨true, by simp [hc, p]⟩)
    simp [he, hf, qUnit, CNFClause.mem_vars, q] at hp
  | @forget trail formula clause _ _ =>
    have hm : [q, p] ∈ formula := by rw [(State.active.inj ht).2]; simp
    exact hn ((State.active.inj hs).2 ▸ Finset.mem_insert_of_mem hm)
  | _ => simp_all

example : ¬ Step .learning (.active Trail.empty qUnit)
    (.active Trail.empty (insert [q, p] qUnit)) :=
  fun h ↦ cannot_learn_fresh h rfl rfl

private def restartFormula : Finset CNFClause := insert [p] binary

-- Restart clears a nonempty trail but keeps the enlarged clause set.
example : Step .learningWithRestart (.active pPropagated restartFormula)
    (.active Trail.empty restartFormula) := .restart rfl

private theorem pPropagated_ne_empty : pPropagated ≠ Trail.empty := by
  intro h
  have he := congrArg Trail.entries h
  simp [pPropagated] at he

private theorem cannot_restart_in_learning {source next : State} (h : Step .learning source next)
    (hs : source = .active pPropagated restartFormula)
    (ht : next = .active Trail.empty restartFormula) : False := by
  cases h with
  | unitPropagate | decide | backjump =>
    have he := congrArg Trail.entries (State.active.inj ht).1
    simp at he
  | learn | forget =>
    exact pPropagated_ne_empty ((State.active.inj hs).1.symm.trans (State.active.inj ht).1)
  | _ => simp_all

example : ¬ Step .learning (.active pPropagated restartFormula)
    (.active Trail.empty restartFormula) := fun h ↦ cannot_restart_in_learning h rfl rfl

private theorem no_basic_step_from_empty {source next : State} (h : Step .basic source next)
    (hsource : source = .active Trail.empty ∅) : False := by
  cases h <;> simp_all

-- Finality for Basic DPLL is independent of the available extension rules.
example : BasicFinal (.active Trail.empty ∅) :=
  basicFinal_iff_forall_not_step.mpr (fun _ h ↦ no_basic_step_from_empty h rfl)

example : InfiniteDerivation .learningWithRestart ∅ (fun _ ↦ .active Trail.empty ∅) :=
  InfiniteDerivation.of_steps rfl (fun _ ↦ .restart rfl)

private theorem no_learning_loop_at_empty {source next : State} (h : Step .learning source next)
    (hs : source = .active Trail.empty ∅) (ht : next = .active Trail.empty ∅) : False := by
  cases h <;> simp_all

-- Without Restart, the same constant run is already blocked at step zero.
example : ¬ InfiniteDerivation .learning ∅ (fun _ ↦ .active Trail.empty ∅) :=
  fun h ↦ no_learning_loop_at_empty (h.step 0) rfl rfl

private def wrongStartRun : Nat → State
  | 0 => .active pPropagated restartFormula
  | _ + 1 => .active Trail.empty restartFormula

-- All steps are legal restarts, but the initial trail is not empty.
example : (∀ n, Step .learningWithRestart (wrongStartRun n) (wrongStartRun (n + 1))) ∧
    ¬ InfiniteDerivation .learningWithRestart restartFormula wrongStartRun := by
  constructor
  · intro n
    cases n <;> exact .restart rfl
  · intro h
    exact pPropagated_ne_empty (State.active.inj h.initial_eq).1

private def failRun : Nat → State
  | 0 => .active Trail.empty ({[]} : Finset CNFClause)
  | _ + 1 => .fail

private theorem no_step_from_fail {rules : RuleSet} {next : State} : ¬ Step rules .fail next := by
  intro h
  cases h

-- The run starts correctly and Fail is legal at index zero, but there is no second step.
example : Step .learningWithRestart (failRun 0) (failRun 1) ∧
    ¬ InfiniteDerivation .learningWithRestart ({[]} : Finset CNFClause) failRun := by
  refine ⟨.fail (clause := []) (by simp) (Trail.falsifies_iff.mpr (by simp)) (by simp), ?_⟩
  intro h
  exact no_step_from_fail (h.step 1)

end Cslib.Algorithms.SAT.AbstractDPLL.Tests
