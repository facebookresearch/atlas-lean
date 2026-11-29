/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.AbstractDPLL.Step
public import Mathlib.Logic.Relation

/-!
# Abstract DPLL derivations and final states

Runs start with the empty trail and the given clause set. Finality for Basic DPLL does
not depend on whether learning and restarting are enabled in the run. At a reachable
conflict, chronological backtracking uses the negated decisions as an entailed clause.

## References

- Robert Nieuwenhuis, Albert Oliveras, Cesare Tinelli, *Solving SAT and SAT Modulo Theories:
  From an Abstract Davis–Putnam–Logemann–Loveland Procedure to DPLL(T)*, J. ACM 53(6),
  2006, 937–977, §§2.2, 2.4, and 2.5 (Lemmas 2.7 and 2.8).
  https://www.cs.upc.edu/~roberto/papers/JACM2006.pdf
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.AbstractDPLL

open Cslib.Logic.LegacyPL

/-- **Finite reachability in Abstract DPLL.** A state is reachable from an input clause set
when a finite (possibly empty) derivation for the chosen rule set goes from the input with an
empty trail to that state. -/
def Reachable (rules : RuleSet) (initial : Finset CNFClause) (state : State) : Prop :=
  Relation.ReflTransGen (Step rules) (.active Trail.empty initial) state

/-- **Trivial derivation.** The start state is reachable in every rule set without taking a
step. -/
theorem reachable_initial (rules : RuleSet) (initial : Finset CNFClause) :
    Reachable rules initial (.active Trail.empty initial) := Relation.ReflTransGen.refl

/-- **Extend a finite derivation.** A step from a reachable state gives another reachable
state in the same rule set. -/
theorem Reachable.tail {rules : RuleSet} {initial : Finset CNFClause} {state next : State}
    (h : Reachable rules initial state) (hstep : Step rules state next) :
    Reachable rules initial next := Relation.ReflTransGen.tail h hstep

/- A model that agrees with the decisions in a prefix agrees with every entry of that prefix. -/
private def PrefixesForced (formula : Finset CNFClause)
    (entries : List ((Nat × Bool) × Bool)) : Prop :=
  ∀ pre, pre <+: entries → ∀ σ, (∀ c ∈ formula, SatisfiesClause σ c) →
    (∀ e ∈ pre, e.2 = true → σ e.1.1 = some e.1.2) →
    ∀ e ∈ pre, σ e.1.1 = some e.1.2

private def RunInvariant : State → Prop
  | .fail => True
  | .active trail formula =>
      (trail.entries.map (fun e ↦ e.1.1)).Nodup ∧ PrefixesForced formula trail.entries

private theorem invariant_empty (formula : Finset CNFClause) :
    RunInvariant (.active Trail.empty formula) := by
  simp [RunInvariant, PrefixesForced]

private theorem invariant_push {trail : Trail} {formula : Finset CNFClause} (literal : Nat × Bool)
    (decision : Bool) (hfree : literal.1 ∉ trail.entries.map (fun e ↦ e.1.1))
    (h : RunInvariant (.active trail formula))
    (hforce : ∀ σ, (∀ c ∈ formula, SatisfiesClause σ c) →
      (∀ e ∈ trail.entries, σ e.1.1 = some e.1.2) →
      (decision = true → σ literal.1 = some literal.2) → σ literal.1 = some literal.2) :
    RunInvariant (.active (trail.push literal decision hfree) formula) := by
  obtain ⟨hnodup, hforced⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [Trail.entries_push, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hnodup, by simp, ?_⟩
    intro a ha b hb hab
    rw [hab, List.mem_singleton.mp hb] at ha
    exact hfree ha
  · intro pre hpre σ hmodel hdec
    rw [Trail.entries_push] at hpre
    have hbase := List.prefix_append trail.entries [(literal, decision)]
    rcases List.prefix_or_prefix_of_prefix hpre hbase with hshort | hlong
    · exact hforced pre hshort σ hmodel hdec
    · by_cases hle : pre.length ≤ trail.entries.length
      · have heq := hlong.eq_of_length_le hle
        subst pre
        exact hforced _ List.prefix_rfl σ hmodel hdec
      · have hlen := hpre.length_le
        have heq : (trail.entries ++ [(literal, decision)]).length ≤ pre.length := by
          simp only [List.length_append, List.length_singleton] at hlen ⊢
          omega
        have hfull := hpre.eq_of_length_le heq
        subst pre
        have hold := hforced trail.entries List.prefix_rfl σ hmodel
          (fun e he ↦ hdec e (hbase.subset he))
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact hold e he
        · rw [List.mem_singleton.mp he]
          exact hforce σ hmodel hold (hdec (literal, decision) (by simp))

/- If the model satisfies the reason and agrees with the preceding entries, its witness
cannot be one of the falsified remainder literals. -/
private theorem forced_literal {trail : Trail} {clause : CNFClause} {literal : Nat × Bool}
    {σ : Nat → Option Bool} (hsat : SatisfiesClause σ clause)
    (hfalse : trail.Falsifies (clause.filter (· != literal)))
    (htrail : ∀ e ∈ trail.entries, σ e.1.1 = some e.1.2) :
    σ literal.1 = some literal.2 := by
  obtain ⟨l, hl, hs⟩ := satisfiesClause_iff.mp hsat
  by_cases he : l = literal
  · simpa only [he] using hs
  · have hm : l ∈ clause.filter (· != literal) := by simp [hl, he]
    obtain ⟨d, hd⟩ := Trail.falsifies_iff.mp hfalse l hm
    have := htrail _ hd
    simp [hs] at this

private theorem invariant_step {rules : RuleSet} {state next : State}
    (hstep : Step rules state next) (h : RunInvariant state) : RunInvariant next := by
  cases hstep with
  | unitPropagate hclause _ hfalse hfree =>
    refine invariant_push _ false hfree h (fun σ hmodel htrail _ ↦ ?_)
    exact forced_literal (hmodel _ hclause) hfalse htrail
  | decide _ hfree =>
    exact invariant_push _ true hfree h (fun _ _ _ hdec ↦ hdec rfl)
  | fail => trivial
  | @backjump trail kept formula conflict reason decision literal suffix hsplit
      _ _ hentails _ hfalse hfree _ =>
    obtain ⟨hnodup, hforced⟩ := h
    have hp : kept.entries <+: trail.entries := by rw [hsplit]; exact List.prefix_append ..
    have hk : RunInvariant (.active kept formula) :=
      ⟨(hp.sublist.map _).nodup hnodup,
        fun pre hpre ↦ hforced pre (hpre.trans hp)⟩
    refine invariant_push _ false hfree hk (fun σ hmodel htrail _ ↦ ?_)
    exact forced_literal (entails_iff.mp hentails σ hmodel) hfalse htrail
  | learn _ _ _ =>
    obtain ⟨hnodup, hforced⟩ := h
    exact ⟨hnodup, fun pre hp σ hmodel ↦ hforced pre hp σ
      (fun c hc ↦ hmodel c (Finset.mem_insert_of_mem hc))⟩
  | forget _ hentails =>
    obtain ⟨hnodup, hforced⟩ := h
    refine ⟨hnodup, fun pre hp σ hmodel ↦ hforced pre hp σ ?_⟩
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact entails_iff.mp hentails σ hmodel
    · exact hmodel _ hc
  | restart => exact invariant_empty _

private theorem reachable_invariant {rules : RuleSet} {initial : Finset CNFClause} {state : State}
    (h : Reachable rules initial state) : RunInvariant state := by
  induction h with
  | refl => exact invariant_empty _
  | tail _ hstep ih => exact invariant_step hstep ih

/- If no decision is contradicted by a partial model, extend it by setting all its unset
 decision variables. The resulting model must agree with all the forced entries too. -/
private theorem entails_decisionClause {trail : Trail} {formula : Finset CNFClause}
    {conflict : CNFClause} (hforced : PrefixesForced formula trail.entries)
    (hconflict : conflict ∈ formula) (hfalse : trail.Falsifies conflict) :
    Entails formula trail.decisionClause := by
  apply entails_iff.mpr
  intro σ hmodel
  by_contra hnot
  let τ (x : Nat) : Option Bool := match σ x with
    | some b => some b
    | none => if ((x, true), true) ∈ trail.entries then some true
              else if ((x, false), true) ∈ trail.entries then some false else none
  have hdec : ∀ e ∈ trail.entries, e.2 = true → τ e.1.1 = some e.1.2 := by
    rintro ⟨⟨x, b⟩, _⟩ he rfl
    have hn : σ x ≠ some (!b) := by
      intro hn
      exact hnot (satisfiesClause_iff.mpr ⟨(x, !b),
        Trail.mem_decisionClause.mpr (by simpa using he), hn⟩)
    cases hσ : σ x with
    | some c =>
      cases b <;> cases c <;> simp_all [τ]
    | none =>
      cases b with
      | true => simp [τ, hσ, he]
      | false =>
        have hne : ((x, true), true) ∉ trail.entries := by
          intro ht
          have hc := trail.consistent ht he rfl
          simp at hc
        simp [τ, hσ, he, hne]
  have hmodel' : ∀ c ∈ formula, SatisfiesClause τ c := by
    intro c hc
    obtain ⟨l, hl, hs⟩ := satisfiesClause_iff.mp (hmodel c hc)
    exact satisfiesClause_iff.mpr ⟨l, hl, by simp [τ, hs]⟩
  have htrail := hforced trail.entries List.prefix_rfl τ hmodel' hdec
  obtain ⟨l, hl, hs⟩ := satisfiesClause_iff.mp (hmodel' conflict hconflict)
  obtain ⟨d, hd⟩ := Trail.falsifies_iff.mp hfalse l hl
  have := htrail _ hd
  simp [hs] at this

/-- **Chronological backtracking at a reachable conflict.** Suppose a finite derivation in
any of the three rule sets reaches an active state with a false current clause. If its trail
splits at the last decision, then a step keeps the earlier prefix, drops that decision and the
following nondecisions, and appends the complement of the decision as a nondecision. The
clause set is unchanged. The negated decisions give an entailed reason, and the variable of
the last decision is fresh on the prefix, by invariants of the derivation.

Source: Nieuwenhuis, Oliveras, and Tinelli, §2.4 and the proofs of Lemmas 2.7 and 2.8. -/
theorem Reachable.backtrack {rules : RuleSet} {initial formula : Finset CNFClause}
    {trail kept : Trail} {conflict : CNFClause} {decision : Nat × Bool}
    {suffix : List ((Nat × Bool) × Bool)} (h : Reachable rules initial (.active trail formula))
    (hsplit : trail.entries = kept.entries ++ (decision, true) :: suffix)
    (hlast : ∀ e ∈ suffix, e.2 = false) (hconflict : conflict ∈ formula)
    (hfalse : trail.Falsifies conflict) :
    ∃ next : Trail, next.entries = kept.entries ++ [((decision.1, !decision.2), false)] ∧
      Step rules (.active trail formula) (.active next formula) := by
  obtain ⟨hnodup, hforced⟩ := reachable_invariant h
  simp only [hsplit, List.map_append, List.map_cons] at hnodup
  have hfree : decision.1 ∉ kept.entries.map (fun e ↦ e.1.1) := by
    intro hm
    exact (List.nodup_append.mp hnodup).2.2 _ hm _ (by simp) rfl
  refine ⟨kept.push (decision.1, !decision.2) false hfree, by simp, ?_⟩
  exact Step.backtrack hsplit hlast hconflict hfalse
    (entails_decisionClause hforced hconflict hfalse) hfree

/-- **Infinite Abstract DPLL derivation.** The first state has an empty trail and the input
clauses, and every consecutive pair in the sequence is a step in the chosen rule set. -/
def InfiniteDerivation (rules : RuleSet) (initial : Finset CNFClause)
    (states : Nat → State) : Prop :=
  states 0 = .active Trail.empty initial ∧ ∀ n, Step rules (states n) (states (n + 1))

/-- **Construct an infinite derivation.** Supply its initial state and a step between each
consecutive pair of states. -/
theorem InfiniteDerivation.of_steps {rules : RuleSet} {initial : Finset CNFClause}
    {states : Nat → State} (hstart : states 0 = .active Trail.empty initial)
    (hstep : ∀ n, Step rules (states n) (states (n + 1))) :
    InfiniteDerivation rules initial states := ⟨hstart, hstep⟩

/-- **First state of an infinite derivation.** Its trail is empty and its database is the
input formula. -/
theorem InfiniteDerivation.initial_eq {rules : RuleSet} {initial : Finset CNFClause}
    {states : Nat → State} (h : InfiniteDerivation rules initial states) :
    states 0 = .active Trail.empty initial := h.1

/-- **Step of an infinite derivation.** Each state is related by one step in the chosen rule
set to the following state. -/
theorem InfiniteDerivation.step {rules : RuleSet} {initial : Finset CNFClause}
    {states : Nat → State} (h : InfiniteDerivation rules initial states) (n : Nat) :
    Step rules (states n) (states (n + 1)) := h.2 n

/-- **Final state for Basic DPLL.** None of UnitPropagate, Decide, Fail, or Backjump can be
applied, irrespective of whether Learn, Forget, or Restart can apply. -/
def BasicFinal (state : State) : Prop :=
  ¬ ∃ next, Step .basic state next

/-- **Test for Basic DPLL finality.** A state is final for Basic DPLL exactly when every
candidate successor is ruled out by the basic transition relation. -/
theorem basicFinal_iff_forall_not_step {state : State} :
    BasicFinal state ↔ ∀ next, ¬ Step .basic state next := not_exists

end Cslib.Algorithms.SAT.AbstractDPLL
