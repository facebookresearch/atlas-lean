/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.ConjunctiveQueryAnswers

/-!
# Tests for answers of a conjunctive query

These tests apply
`Cslib.Databases.ConjunctiveQueries.WithConstants.mem_answers_iff_databaseActiveDomain`
to a query with two body atoms, a constant, a body-only variable and repeated head positions.
`CSLibExtTest.ComputerScience.ConjunctiveQueryAnswers.repeated_head_answer` verifies its tuple.
They check both characterizations, answer properties, Boolean truth and failure, and the need
for range restriction. They also check values from a relation outside the query's schema.
-/

public section

namespace CSLibExtTest.ComputerScience.ConjunctiveQueryAnswers

open Cslib.Databases.ConjunctiveQueries (DB Assign)
open Cslib.Databases.ConjunctiveQueries.WithConstants

private def schema : Schema := ⟨{0, 1}, fun r => if r = 0 then 3 else 2⟩

private def database : DB := fun r =>
  if r = 0 then {[7, 11, 5]} else if r = 1 then {[11, 13]}
  else if r = 2 then {[99]} else ∅

private def query : Query :=
  ⟨[.var 1, .var 0, .var 1], [(0, [.var 0, .var 1, .const 5]), (1, [.var 1, .var 5])]⟩

private theorem admissible : query.Admissible schema := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> simp [query, schema, Term.isVar]

private def assignment : Assign := fun v =>
  if v = 0 then 7 else if v = 1 then 11 else if v = 5 then 13 else 0

private theorem satisfies : Satisfies database query assignment := by
  simp [Satisfies, query, database, assignment, Term.eval]

private theorem assignment_domain :
    ∀ v ∈ query.varOrder, assignment v ∈ databaseActiveDomain database := by
  have h7 : 7 ∈ databaseActiveDomain database :=
    ⟨0, [7, 11, 5], by simp [database], by simp⟩
  have h11 : 11 ∈ databaseActiveDomain database :=
    ⟨0, [7, 11, 5], by simp [database], by simp⟩
  have h13 : 13 ∈ databaseActiveDomain database :=
    ⟨1, [11, 13], by simp [database], by simp⟩
  intro v hv
  have hv' : v = 0 ∨ v = 1 ∨ v = 5 := by
    simpa [query, Query.varOrder, Query.headVars, Query.bodyVars, Term.vars] using hv
  rcases hv' with rfl | rfl | rfl <;> simp_all [assignment]

/-- `CSLibExtTest.ComputerScience.ConjunctiveQueryAnswers.repeated_head_answer` preserves
the repeated head variable in both output positions. -/
public theorem repeated_head_answer :
    [11, 7, 11] ∈ answers
      (fun r => if r = 0 then {[7, 11, 5]} else if r = 1 then {[11, 13]}
        else if r = 2 then {[99]} else ∅)
      ⟨[.var 1, .var 0, .var 1],
        [(0, [.var 0, .var 1, .const 5]), (1, [.var 1, .var 5])]⟩ := by
  change [11, 7, 11] ∈ answers database query
  apply (mem_answers_iff_databaseActiveDomain schema query admissible database
      [11, 7, 11]).1.mpr
  exact ⟨assignment, assignment_domain, satisfies, by simp [query, Term.eval, assignment]⟩

example : ∃ σ : Assign, σ 5 ∈ databaseActiveDomain database ∧ σ 5 = 13 := by
  obtain ⟨σ, hdom, hσ, _⟩ :=
    (mem_answers_iff_databaseActiveDomain schema query admissible database
      [11, 7, 11]).1.mp repeated_head_answer
  refine ⟨σ, hdom 5 (by simp [query, Query.varOrder, Query.headVars,
    Query.bodyVars, Term.vars]), ?_⟩
  have hfact := hσ (1, [.var 1, .var 5]) (by simp [query])
  exact (by simpa [database, Term.eval] using hfact : σ 1 = 11 ∧ σ 5 = 13).2

example : ∃ h : Term → ℕ, h (.const 5) = 5 ∧ h (.var 5) = 13 ∧
    query.head.map h = [11, 7, 11] := by
  obtain ⟨h, _, hc, hb, hh⟩ :=
    (mem_answers_iff_databaseActiveDomain schema query admissible database
      [11, 7, 11]).2.1.mp repeated_head_answer
  have hfact := hb (1, [.var 1, .var 5]) (by simp [query])
  refine ⟨h, hc 5 (by simp [query, Query.consts, Term.consts]), ?_, hh⟩
  exact (by simpa [database] using hfact : h (.var 1) = 11 ∧ h (.var 5) = 13).2

example : [11, 7, 11] ∈ answers database query := by
  apply (mem_answers_iff_databaseActiveDomain schema query admissible database
      [11, 7, 11]).2.1.mpr
  refine ⟨Term.eval assignment, ?_, fun _ _ => rfl, satisfies,
    by simp [query, Term.eval, assignment]⟩
  intro u hu
  have h5 : 5 ∈ databaseActiveDomain database :=
    ⟨0, [7, 11, 5], by simp [database], by simp⟩
  have hu' : u = .var 1 ∨ u = .var 0 ∨ u = .const 5 ∨ u = .var 5 := by
    simpa [query, or_assoc, or_left_comm, or_comm] using hu
  rcases hu' with rfl | rfl | rfl | rfl
  · exact assignment_domain 1 (by simp [query, Query.varOrder, Query.headVars,
      Query.bodyVars, Term.vars])
  · exact assignment_domain 0 (by simp [query, Query.varOrder, Query.headVars,
      Query.bodyVars, Term.vars])
  · exact h5
  · exact assignment_domain 5 (by simp [query, Query.varOrder, Query.headVars,
      Query.bodyVars, Term.vars])

example : [11, 7, 11].length = query.head.length ∧
    ∀ x ∈ [11, 7, 11], x ∈ databaseActiveDomain database := by
  exact (mem_answers_iff_databaseActiveDomain schema query admissible database
    [11, 7, 11]).2.2 repeated_head_answer

example : [11, 7] ∉ answers database query := by
  intro ht
  have hlen :=
    (mem_answers_iff_databaseActiveDomain schema query admissible database [11, 7]).2.2 ht
  have : False := by simpa [query] using hlen.1
  exact this

example : 99 ∈ databaseActiveDomain database := by
  exact ⟨2, [99], by simp [database], by simp⟩

private def booleanQuery : Query := { query with head := [] }

private theorem boolean_admissible : booleanQuery.Admissible schema := by
  exact ⟨admissible.body_ne_nil, by simp [booleanQuery], by simp [booleanQuery],
    admissible.body_typed⟩

example : [] ∈ answers database booleanQuery := by
  apply (mem_answers_iff_databaseActiveDomain schema booleanQuery boolean_admissible
    database []).1.mpr
  exact ⟨assignment, by simpa [booleanQuery, Query.varOrder, Query.headVars, Query.bodyVars,
    query, Term.vars] using assignment_domain, satisfies, rfl⟩

example : [7] ∉ answers database booleanQuery := by
  intro ht
  have hlen :=
    (mem_answers_iff_databaseActiveDomain schema booleanQuery boolean_admissible database
      [7]).2.2 ht
  have : False := by simpa [booleanQuery] using hlen.1
  exact this

private def wrongConstant : Query := ⟨[], [(0, [.var 0, .var 1, .const 6])]⟩

private theorem wrongConstant_admissible : wrongConstant.Admissible schema := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> simp [wrongConstant, schema]

example : [] ∉ answers database wrongConstant := by
  intro ht
  obtain ⟨h, _, hc, hb, _⟩ :=
    (mem_answers_iff_databaseActiveDomain schema wrongConstant
      wrongConstant_admissible database []).2.1.mp ht
  have hfix := hc 6 (by simp [wrongConstant, Query.consts, Term.consts])
  have hfact := hb (0, [.var 0, .var 1, .const 6]) (by simp [wrongConstant])
  simp [database, hfix] at hfact

example : ∃ Q : Query, [42] ∈ answers database Q ∧
    42 ∉ databaseActiveDomain database := by
  refine ⟨⟨[.var 3], [(0, [.const 7, .const 11, .const 5])]⟩, ?_, ?_⟩
  · exact ⟨fun _ => 42, by simp [Satisfies, database, Term.eval], rfl⟩
  · rintro ⟨r, row, hrow, hx⟩
    simp only [database] at hrow
    split_ifs at hrow <;> simp_all

end CSLibExtTest.ComputerScience.ConjunctiveQueryAnswers
