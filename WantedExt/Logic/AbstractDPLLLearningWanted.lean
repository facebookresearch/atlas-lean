/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.SAT.AbstractDPLL.State
public import Mathlib.Logic.Relation

@[expose] public section

namespace Cslib.Algorithms.SAT.AbstractDPLL.Wanted

open Cslib.Logic.LegacyPL

/-- Entailment of a clause by a finite database over partial models, as in the source's §2.1. -/
def EntailsClause (formula : Finset CNFClause) (clause : CNFClause) : Prop :=
  Entails formula clause

/-- The transition systems of abstract DPLL, their derivations and Basic DPLL finality.
Clauses use the existing finite-list representation; the database is a finite set, and trails
are consistent sequences of annotated literals. Variable indices range over all natural numbers.
Entailment quantifies over partial assignments satisfying every database clause; a clause is
satisfied only when one of its literals is assigned its indicated polarity. -/
structure DpllWithLearning where
  step : RuleSet → State → State → Prop
  reachable : RuleSet → Finset CNFClause → State → Prop
  infiniteDerivation : RuleSet → Finset CNFClause → (Nat → State) → Prop
  final : State → Prop
  /-- Exactly UnitPropagate, Decide, Fail and Backjump are Basic DPLL steps. -/
  basic_iff : ∀ (s t : State), step .basic s t ↔
    (∃ (M : Trail) (F : Finset CNFClause) (C : CNFClause) (l : Nat × Bool)
        (hfree : l.1 ∉ M.entries.map (fun e ↦ e.1.1)),
      C ∈ F ∧ l ∈ C ∧ M.Falsifies (C.filter (· != l)) ∧
      s = .active M F ∧ t = .active (M.push l false hfree) F) ∨
    (∃ (M : Trail) (F : Finset CNFClause) (l : Nat × Bool)
        (hfree : l.1 ∉ M.entries.map (fun e ↦ e.1.1)),
      (∃ C ∈ F, l.1 ∈ C.vars) ∧
      s = .active M F ∧ t = .active (M.push l true hfree) F) ∨
    (∃ (M : Trail) (F : Finset CNFClause) (C : CNFClause),
      C ∈ F ∧ M.Falsifies C ∧ (∀ e ∈ M.entries, e.2 = false) ∧
      s = .active M F ∧ t = .fail) ∨
    (∃ (M kept : Trail) (F : Finset CNFClause) (C reason : CNFClause)
        (d l : Nat × Bool) (N : List ((Nat × Bool) × Bool))
        (hfree : l.1 ∉ kept.entries.map (fun e ↦ e.1.1)),
      M.entries = kept.entries ++ (d, true) :: N ∧
      C ∈ F ∧ M.Falsifies C ∧ EntailsClause F reason ∧
      l ∈ reason ∧ kept.Falsifies (reason.filter (· != l)) ∧
      ((∃ D ∈ F, l.1 ∈ D.vars) ∨ l.1 ∈ M.entries.map (fun e ↦ e.1.1)) ∧
      s = .active M F ∧ t = .active (kept.push l false hfree) F)
  /-- Learning adds exactly Learn and Forget, without priorities or freshness restrictions. -/
  learning_iff : ∀ (s t : State), step .learning s t ↔
    step .basic s t ∨
    (∃ (M : Trail) (F : Finset CNFClause) (C : CNFClause),
      (∀ x ∈ C.vars, (∃ D ∈ F, x ∈ D.vars) ∨
        x ∈ M.entries.map (fun e ↦ e.1.1)) ∧
      EntailsClause F C ∧ s = .active M F ∧ t = .active M (insert C F)) ∨
    (∃ (M : Trail) (F : Finset CNFClause) (C : CNFClause),
      EntailsClause F C ∧ s = .active M (insert C F) ∧ t = .active M F)
  /-- The restart extension adds exactly the rule that clears the trail. -/
  restart_iff : ∀ (s t : State), step .learningWithRestart s t ↔
    step .learning s t ∨
    ∃ (M : Trail) (F : Finset CNFClause), s = .active M F ∧ t = .active Trail.empty F
  /-- Finite derivations start with the empty trail and the input database. -/
  reachable_iff : ∀ (rules : RuleSet) (F : Finset CNFClause) (s : State),
    reachable rules F s ↔ Relation.ReflTransGen (step rules) (.active Trail.empty F) s
  /-- Infinite derivations have the same initial state and one step at each index. -/
  infiniteDerivation_iff : ∀ (rules : RuleSet) (F : Finset CNFClause) (states : Nat → State),
    infiniteDerivation rules F states ↔
      states 0 = .active Trail.empty F ∧ ∀ n, step rules (states n) (states (n + 1))
  /-- Finality is measured against Basic DPLL even when learning or restarts are enabled. -/
  final_iff : ∀ (s : State), final s ↔ ∀ t, ¬ step .basic s t
  /-- An entry's decision level counts decisions in the prefix through that entry. -/
  decision_level : ∀ (M : Trail) (i : Nat),
    M.decisionLevelAt i = ((M.entries.take (i + 1)).filter Prod.snd).length
  /-- Chronological backtracking uses the clause of negated decisions at the last decision. -/
  chronological_backtrack : ∀ (rules : RuleSet) (M kept : Trail) (F : Finset CNFClause)
    (C : CNFClause) (d : Nat × Bool) (N : List ((Nat × Bool) × Bool))
    (hfree : d.1 ∉ kept.entries.map (fun e ↦ e.1.1)),
    M.entries = kept.entries ++ (d, true) :: N →
    (∀ e ∈ N, e.2 = false) → C ∈ F → M.Falsifies C →
    EntailsClause F M.decisionClause →
    step rules (.active M F) (.active (kept.push (d.1, !d.2) false hfree) F)

/-- **Abstract DPLL with learning.** The Basic DPLL transition system consists exactly of
UnitPropagate, Decide, Fail and Backjump, with every Backjump side condition. Learning adds
Learn for entailed clauses using only existing atoms and Forget for clauses entailed by the
retained database. Restart optionally clears the trail. Derivations start with an empty trail;
finality excludes every Basic DPLL step. Decision levels count decision literals, and
chronological backtracking is Backjump with the clause of negated decisions. The finite
clauses and finite database represent a propositional CNF formula; consistent annotated trails
represent partial assignments. Reuses the existing states, trails and decision-level operations.

Source: R. Nieuwenhuis, A. Oliveras and C. Tinelli, "Solving SAT and SAT modulo theories:
from an abstract Davis–Putnam–Logemann–Loveland procedure to DPLL(T)", Journal of the ACM
53(6):937–977, 2006, Section 2, Definitions 2.1, 2.4, 2.5 and 2.14,
https://www.cs.upc.edu/~roberto/papers/JACM2006.pdf. -/
public def_wanted dpllWithLearning : DpllWithLearning

end Cslib.Algorithms.SAT.AbstractDPLL.Wanted
