/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.AbstractDPLL.State

/-!
# Abstract DPLL with learning

This is the nondeterministic propositional transition system with semantic entailment as a
premise. Backjump does not itself learn a clause or require a resolution certificate, and no
priority between applicable rules is imposed.

## References

- Robert Nieuwenhuis, Albert Oliveras, Cesare Tinelli, *Solving SAT and SAT Modulo Theories:
  From an Abstract Davis–Putnam–Logemann–Loveland Procedure to DPLL(T)*, J. ACM 53(6),
  2006, 937–977, §2, Definitions 2.1, 2.4, 2.5, and 2.14.
  https://www.cs.upc.edu/~roberto/papers/JACM2006.pdf
-/

public section

namespace Cslib.Algorithms.SAT.AbstractDPLL

open Cslib.Logic.LegacyPL

/-- **Abstract DPLL with learning.** The one-step relation on failure states and pairs of a
consistent annotated trail and a finite clause set. For every rule set, Basic DPLL permits:

- UnitPropagate: append an undefined literal as a nondecision if a current clause contains it
  and all other literals of that clause are false on the trail.
- Decide: append an undefined literal as a decision if either polarity occurs in the current
  clauses.
- Fail: go to the distinguished failure state when a current clause is false and the trail
  has no decisions.
- Backjump: if a current clause is false, drop a decision and the entire suffix after it.
  Append a nondecision literal that is undefined on the retained prefix and whose variable
  occurs in the old trail or current clauses. There must be an entailed reason clause
  containing the appended literal, with every other literal false on the retained prefix.

Both learning systems also permit Learn, which inserts an entailed clause mentioning only
variables of the current clauses or trail, and Forget, which goes from the retained database
with an inserted clause to the retained database when it entails that clause. After Forget,
Learn may not add the clause back, since Learn also checks variable occurrence. Either rule
can leave the database unchanged when the clause is already present. Only the restart-enabled
system permits Restart, which clears the trail without changing the clauses, even if the
trail is already empty. There are no steps out of failure. A clause is falsified when every
literal has its complement on the trail, including vacuously for the empty clause. Entailment
quantifies over all consistent partial assignments that contain a true literal of every clause
of the relevant database.

Source: Nieuwenhuis, Oliveras, and Tinelli, J. ACM 53(6), 2006, Definitions 2.1, 2.4, 2.5,
and 2.14. -/
inductive Step (rules : RuleSet) : State → State → Prop where
  /-- **Unit propagation.** Force the only literal not false in a current clause, provided it
  is undefined, and leave the database unchanged. -/
  | unitPropagate {trail : Trail} {formula : Finset CNFClause} {clause : CNFClause}
      {literal : Nat × Bool} (hclause : clause ∈ formula) (hmem : literal ∈ clause)
      (hfalse : trail.Falsifies (clause.filter (· != literal)))
      (hfree : literal.1 ∉ trail.entries.map (fun e ↦ e.1.1)) :
      Step rules (.active trail formula) (.active (trail.push literal false hfree) formula)
  /-- **Decision.** Assign either polarity of an undefined variable occurring in the database. -/
  | decide {trail : Trail} {formula : Finset CNFClause} {literal : Nat × Bool}
      (hvar : ∃ clause ∈ formula, literal.1 ∈ clause.vars)
      (hfree : literal.1 ∉ trail.entries.map (fun e ↦ e.1.1)) :
      Step rules (.active trail formula) (.active (trail.push literal true hfree) formula)
  /-- **Failure.** A false current clause and a decision-free trail lead to failure. -/
  | fail {trail : Trail} {formula : Finset CNFClause} {clause : CNFClause}
      (hclause : clause ∈ formula) (hfalse : trail.Falsifies clause)
      (hnoDecision : ∀ e ∈ trail.entries, e.2 = false) :
      Step rules (.active trail formula) .fail
  /-- **Backjump.** From a conflict, cut the trail at a decision and force a literal on the
  retained prefix using an entailed clause. The new literal's variable must occur in the old
  trail or current clauses. The clause set does not change. -/
  | backjump {trail kept : Trail} {formula : Finset CNFClause} {conflict reason : CNFClause}
      {decision literal : Nat × Bool} {suffix : List ((Nat × Bool) × Bool)}
      (hsplit : trail.entries = kept.entries ++ (decision, true) :: suffix)
      (hconflict : conflict ∈ formula) (hfalse : trail.Falsifies conflict)
      (hentails : Entails formula reason)
      (hmem : literal ∈ reason) (hrest : kept.Falsifies (reason.filter (· != literal)))
      (hfree : literal.1 ∉ kept.entries.map (fun e ↦ e.1.1))
      (hvar : (∃ c ∈ formula, literal.1 ∈ c.vars) ∨
        literal.1 ∈ trail.entries.map (fun e ↦ e.1.1)) :
      Step rules (.active trail formula) (.active (kept.push literal false hfree) formula)
  /-- **Learning.** In a learning system, insert an entailed clause whose atoms all already
  occur in the trail or the current clauses. -/
  | learn {trail : Trail} {formula : Finset CNFClause} {clause : CNFClause}
      (henabled : rules ≠ .basic)
      (hvars : ∀ x ∈ clause.vars,
        (∃ c ∈ formula, x ∈ c.vars) ∨ x ∈ trail.entries.map (fun e ↦ e.1.1))
      (hentails : Entails formula clause) :
      Step rules (.active trail formula) (.active trail (insert clause formula))
  /-- **Forgetting.** In a learning system, step from the retained database with a clause
  inserted to the retained database itself, provided the retained database entails that clause.
  If the retained database already contains the clause, insertion leaves it unchanged and the
  rule is a self-loop. -/
  | forget {trail : Trail} {formula : Finset CNFClause} {clause : CNFClause}
      (henabled : rules ≠ .basic)
      (hentails : Entails formula clause) :
      Step rules (.active trail (insert clause formula)) (.active trail formula)
  /-- **Restart.** In the restart-enabled system, discard the entire trail and keep the
  current clause set. -/
  | restart {trail : Trail} {formula : Finset CNFClause} (henabled : rules = .learningWithRestart) :
      Step rules (.active trail formula) (.active Trail.empty formula)

/-- **Chronological backtracking as a Backjump.** Suppose a current clause is false, the last
 decision sets `decision`, its variable is not on the earlier prefix, and the current clauses
 entail the clause of negated decisions. Then one can drop that decision and all subsequent
 entries and append its complement as a nondecision, keeping the database unchanged.

Source: Nieuwenhuis, Oliveras, and Tinelli, §2.4, the discussion following Definition 2.4. -/
theorem Step.backtrack {rules : RuleSet} {trail kept : Trail} {formula : Finset CNFClause}
    {conflict : CNFClause} {decision : Nat × Bool} {suffix : List ((Nat × Bool) × Bool)}
    (hsplit : trail.entries = kept.entries ++ (decision, true) :: suffix)
    (hlast : ∀ e ∈ suffix, e.2 = false)
    (hconflict : conflict ∈ formula) (hfalse : trail.Falsifies conflict)
    (hentails : Entails formula trail.decisionClause)
    (hfree : decision.1 ∉ kept.entries.map (fun e ↦ e.1.1)) :
    Step rules (.active trail formula)
      (.active (kept.push (decision.1, !decision.2) false hfree) formula) := by
  have hdecision : (decision, true) ∈ trail.entries := by simp [hsplit]
  refine .backjump (literal := (decision.1, !decision.2)) hsplit hconflict hfalse hentails ?_ ?_
    hfree ?_
  · exact Trail.mem_decisionClause.mpr (by simpa using hdecision)
  · refine Trail.falsifies_iff.mpr ?_
    intro l hl
    obtain ⟨hmem, hne⟩ := List.mem_filter.mp hl
    have hentry := Trail.mem_decisionClause.mp hmem
    rw [hsplit, List.mem_append, List.mem_cons] at hentry
    rcases hentry with hp | heq | hs
    · exact ⟨true, hp⟩
    · exfalso
      apply (bne_iff_ne.mp hne)
      have hcompl : (l.1, !l.2) = decision := congrArg Prod.fst heq
      rw [← hcompl]
      simp
    · have hd := hlast _ hs
      simp at hd
  · exact Or.inr (List.mem_map.mpr ⟨_, hdecision, rfl⟩)

end Cslib.Algorithms.SAT.AbstractDPLL
