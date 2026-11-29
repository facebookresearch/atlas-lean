/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Restriction
public import Mathlib.Data.Finset.Insert

/-!
# Abstract DPLL states and decision levels

The trail stores annotated literals in chronological order, without permitting opposite
polarities of the same variable. The clause database is a finite set of CSLib CNF clauses.
Entailment quantifies over partial assignments with a true literal in every database clause.

## References

- Robert Nieuwenhuis, Albert Oliveras, Cesare Tinelli, *Solving SAT and SAT Modulo Theories:
  From an Abstract Davis–Putnam–Logemann–Loveland Procedure to DPLL(T)*, J. ACM 53(6),
  2006, 937–977, §§2.1–2.3, and §2.4 for the chronological backtrack clause.
  https://www.cs.upc.edu/~roberto/papers/JACM2006.pdf
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.AbstractDPLL

open Cslib.Logic.LegacyPL

/-- **Clause satisfaction by a partial assignment.** A consistent partial assignment `σ`
assigns `none` to unset variables and `some b` to a variable assigned Boolean value `b`.
It satisfies a clause if the clause contains a literal `(x, b)` with `σ x = some b`. The
empty clause is not satisfied; a clause containing both polarities of an unset variable
is not satisfied by that pair alone. This is the model semantics of §2.1. -/
def SatisfiesClause (σ : Nat → Option Bool) (clause : CNFClause) : Prop :=
  ∃ literal ∈ clause, σ literal.1 = some literal.2

/-- **Signed witness of partial satisfaction.** A clause is satisfied precisely when it
contains a literal whose polarity is assigned to its variable. -/
theorem satisfiesClause_iff {σ : Nat → Option Bool} {clause : CNFClause} :
    SatisfiesClause σ clause ↔ ∃ literal ∈ clause, σ literal.1 = some literal.2 := Iff.rfl

/-- **Entailment over partial models.** The database entails a clause if every partial
assignment satisfying every clause in the database also satisfies that clause. This includes
assignments that leave variables unset, as in §2.1 and Definitions 2.4 and 2.5. -/
def Entails (formula : Finset CNFClause) (clause : CNFClause) : Prop :=
  ∀ σ, (∀ c ∈ formula, SatisfiesClause σ c) → SatisfiesClause σ clause

/-- **Entailment test over partial models.** Every partial model of the database must
satisfy the indicated clause. -/
theorem entails_iff {formula : Finset CNFClause} {clause : CNFClause} :
    Entails formula clause ↔
      ∀ σ, (∀ c ∈ formula, SatisfiesClause σ c) → SatisfiesClause σ clause := Iff.rfl

/-- **Abstract DPLL rule sets.** Basic DPLL, Basic DPLL with learning and forgetting, or the
latter system with restarts also enabled. -/
inductive RuleSet where
  /-- **Basic rules.** UnitPropagate, Decide, Fail, and Backjump. -/
  | basic
  /-- **Learning rules.** The basic rules together with Learn and Forget. -/
  | learning
  /-- **Restart-enabled rules.** The learning rules together with Restart. -/
  | learningWithRestart
  deriving DecidableEq

/-- **Abstract DPLL trail.** A sequence of literals `(variable, polarity)` with a decision bit
for each entry. Raw trails allow repeated entries for a variable if every occurrence has the
same polarity. In contrast, `Trail.push` requires a variable not yet present. -/
@[ext]
structure Trail where
  /-- **Annotated entries.** Entries run oldest first; a true annotation denotes a decision. -/
  entries : List ((Nat × Bool) × Bool)
  /-- **Consistency.** Entries for the same variable give it the same truth value. -/
  consistent : ∀ ⦃a b⦄, a ∈ entries → b ∈ entries → a.1.1 = b.1.1 → a.1.2 = b.1.2

/-- **Abstract DPLL state.** Either the distinguished failure state or a consistent trail and a
finite set of clauses. -/
inductive State where
  /-- **Failure.** The distinguished `FailState`, without a trail or clauses. -/
  | fail
  /-- **Active state.** A trail and the current clause database. -/
  | active (trail : Trail) (formula : Finset CNFClause)

namespace Trail

/-- **Empty trail.** The consistent trail with no entries. -/
def empty : Trail := ⟨[], by simp⟩

/-- **Entries of the empty trail.** There are no annotations or assignments. -/
@[simp]
theorem entries_empty : empty.entries = [] := rfl

/-- **Extend a trail.** Append an annotated literal at the end of the trail, provided its
variable does not already occur. -/
def push (trail : Trail) (literal : Nat × Bool) (decision : Bool)
    (hfree : literal.1 ∉ trail.entries.map (fun e ↦ e.1.1)) : Trail where
  entries := trail.entries ++ [(literal, decision)]
  consistent := by
    have fresh (e : (Nat × Bool) × Bool) (he : e ∈ trail.entries)
        (hx : e.1.1 = literal.1) : False :=
      hfree (List.mem_map.mpr ⟨e, he, hx⟩)
    intro a b ha hb hvar
    simp only [List.mem_append, List.mem_singleton] at ha hb
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · exact trail.consistent ha hb hvar
    · exact (fresh _ ha hvar).elim
    · exact (fresh _ hb hvar.symm).elim
    · rfl

/-- **Entries after a push.** The new annotated entry follows all the old entries. -/
@[simp]
theorem entries_push (trail : Trail) (literal : Nat × Bool) (decision : Bool)
    (hfree : literal.1 ∉ trail.entries.map (fun e ↦ e.1.1)) :
    (trail.push literal decision hfree).entries = trail.entries ++ [(literal, decision)] := rfl

/-- **Falsified clause.** Every literal of the clause has its complement on the trail,
regardless of the decision annotation. The empty clause is false on every trail. -/
def Falsifies (trail : Trail) (clause : CNFClause) : Prop :=
  ∀ literal ∈ clause, (literal.1, !literal.2) ∈ trail.entries.map Prod.fst

/-- **Falsification by complementary occurrences.** Each clause literal must have an
explicitly present complement annotated with some decision bit. -/
theorem falsifies_iff {trail : Trail} {clause : CNFClause} :
    trail.Falsifies clause ↔
      ∀ literal ∈ clause, ∃ decision, ((literal.1, !literal.2), decision) ∈ trail.entries := by
  simp only [Falsifies, List.mem_map]
  constructor
  · intro h l hl
    obtain ⟨⟨_, d⟩, he, rfl⟩ := h l hl
    exact ⟨d, he⟩
  · intro h l hl
    obtain ⟨d, he⟩ := h l hl
    exact ⟨_, he, rfl⟩

/-- **Decision level at an index.** At zero-based index `i`, count the decisions in the prefix
through `i`, including the entry at `i` if it is a decision. Entries before the first decision
are at level zero. An index past the end gives the total decision count. -/
def decisionLevelAt (trail : Trail) (i : Nat) : Nat :=
  (trail.entries.take (i + 1)).countP Prod.snd

/-- **Count the decision entries of a prefix.** The decision level equals the length of the
prefix through `i` after removing all nondecision entries. -/
theorem decisionLevelAt_eq_length_filter (trail : Trail) (i : Nat) :
    trail.decisionLevelAt i = ((trail.entries.take (i + 1)).filter Prod.snd).length :=
  List.countP_eq_length_filter

/-- **Chronological backtrack clause.** Negate the decision literals in trail order, omitting
all propagated literals. This is the reason clause used for chronological backtracking. -/
def decisionClause (trail : Trail) : CNFClause :=
  (trail.entries.filter Prod.snd).map (fun e ↦ (e.1.1, !e.1.2))

/-- **Literals of the chronological backtrack clause.** A literal is in the decision clause
exactly when the trail contains its complement marked as a decision. -/
theorem mem_decisionClause {trail : Trail} {literal : Nat × Bool} :
    literal ∈ trail.decisionClause ↔ ((literal.1, !literal.2), true) ∈ trail.entries := by
  obtain ⟨x, b⟩ := literal
  simp only [decisionClause, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨⟨y, c⟩, d⟩, ⟨he, hd⟩, h⟩
    cases d <;> cases c <;> cases b <;> simp_all
  · intro h
    exact ⟨((x, !b), true), ⟨h, rfl⟩, by simp⟩

end Trail
end Cslib.Algorithms.SAT.AbstractDPLL
