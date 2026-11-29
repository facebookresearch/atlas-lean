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

private theorem binary_entails_p (v : Nat → Bool) (h : ∀ c ∈ binary, CNFClause.Satisfies v c) :
    CNFClause.Satisfies v [p] := by
  have hpq := h [p, q] (by simp [binary])
  have hpnq := h [p, nq] (by simp [binary])
  cases hv : v 0 <;> cases hw : v 1 <;> simp_all [p, q, nq]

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
    (by simp) (by simp [binary]) binary_conflict ?_ hf
  intro v hv
  obtain ⟨l, hl, hsat⟩ := CNFClause.satisfies_def.mp (hv [p, nq] (by simp [binary]))
  refine CNFClause.satisfies_def.mpr ⟨l, Trail.mem_decisionClause.mpr ?_, hsat⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> simp [p, np, q, nq, npqDecided]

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

-- `[p]` is not redundant on its own: the all-false assignment satisfies the empty database.
private theorem cannot_forget_unit {source next : State} (h : Step .learning source next)
    (hs : source = .active Trail.empty pUnit) (ht : next = .active Trail.empty ∅) : False := by
  cases h with
  | @forget trail formula clause _ hentails =>
    have hm : clause ∈ pUnit := by
      rw [← (State.active.inj hs).2]
      exact Finset.mem_insert_self _ _
    have hc : clause = [p] := Finset.mem_singleton.mp hm
    have hv := hentails (fun _ ↦ false) (by simp [(State.active.inj ht).2])
    simp [hc, p] at hv
  | _ => simp_all [pUnit]

example : ¬ Step .learning (.active Trail.empty pUnit) (.active Trail.empty ∅) :=
  fun h ↦ cannot_forget_unit h rfl rfl

-- `p ∨ ¬p` is a tautology, but its variable must still occur in the input state.
private theorem cannot_learn_fresh {source next : State} (h : Step .learning source next)
    (hs : source = .active Trail.empty ∅) (ht : next = .active Trail.empty ({[p, np]})) :
    False := by
  cases h with
  | @learn trail formula clause _ hvars _ =>
    have hm : clause ∈ ({[p, np]} : Finset CNFClause) := by
      rw [← (State.active.inj ht).2]
      exact Finset.mem_insert_self _ _
    have hc : clause = [p, np] := Finset.mem_singleton.mp hm
    have hv := hvars 0 (CNFClause.mem_vars.mpr ⟨true, by simp [hc, p]⟩)
    obtain ⟨he, hf⟩ := State.active.inj hs
    simp [he, hf] at hv
  | _ => simp_all

example : ¬ Step .learning (.active Trail.empty ∅) (.active Trail.empty ({[p, np]})) :=
  fun h ↦ cannot_learn_fresh h rfl rfl

example : Step .learning (.active pPropagated ∅)
    (.active pPropagated (insert [p, np] ∅)) := by
  refine .learn (by decide) ?_ ?_
  · intro x hx
    obtain ⟨b, hb⟩ := CNFClause.mem_vars.mp hx
    have h0 : x = 0 := by
      rcases List.mem_cons.mp hb with he | he
      · exact congrArg Prod.fst he
      · exact congrArg Prod.fst (List.mem_singleton.mp he)
    simp [h0, pPropagated, p]
  · intro v _
    cases hv : v 0 <;> simp [p, np, hv]

-- Restart clears a nonempty trail but keeps the enlarged clause set.
example : Step .learningWithRestart (.active pPropagated (insert [p] binary))
    (.active Trail.empty (insert [p] binary)) := .restart rfl

private theorem no_basic_step_from_empty {source next : State} (h : Step .basic source next)
    (hsource : source = .active Trail.empty ∅) : False := by
  cases h <;> simp_all

-- Finality for Basic DPLL is independent of the available extension rules.
example : BasicFinal (.active Trail.empty ∅) :=
  basicFinal_iff_forall_not_step.mpr (fun _ h ↦ no_basic_step_from_empty h rfl)

example : InfiniteDerivation .learningWithRestart ∅ (fun _ ↦ .active Trail.empty ∅) :=
  InfiniteDerivation.of_steps rfl (fun _ ↦ .restart rfl)

example {rules : RuleSet} {next : State} : ¬ Step rules .fail next := by
  intro h
  cases h

end Cslib.Algorithms.SAT.AbstractDPLL.Tests
