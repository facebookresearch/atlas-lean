/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.SafeConjunctiveQueries

/-!
# Tests for safe conjunctive queries

Queries over a binary relation `R` (relation `0`), with variables `x, y = 0, 1`:
* The boundary query `Q(x) :-` (head `[x]`, empty body) is not safe. On the empty database
  every one-element tuple is an answer, so the answer set is infinite and leaves the (empty)
  active domain, while the active-domain semantics gives no answer: the active-domain lemmas do
  not apply to it.
* `Q(x, x, 7) :- R(x, y)` is safe; on the facts `R(1, 2)` and `R(3, 4)` its answers are
  `[1, 1, 7]` and `[3, 3, 7]`, computed by head reconstruction over the active domain
  `{1, 2, 3, 4, 7}` (the repeated variable repeats its value, the constant `7` is kept).
* `Q(y, x, y) :- R(x, y)` fixes the head-variable order `[0, 1]`.
* `Q(7) :-` (a constant head, empty body) is safe, with the single answer `[7]`.
-/

@[expose] public section

namespace Cslib.Databases.SafeConjunctiveQueriesTests

open Cslib.Databases.ConjunctiveQueries (DB CQ)
open Cslib.Databases.ConjunctiveQueries.WithConstants

/-- The empty database: no relation has a fact. -/
def emptyDB : DB := fun _ => ∅

/-- The boundary query `Q(x) :-`: head `[x]`, empty body. -/
def boundary : Query := ⟨[.var 0], []⟩

/-- The boundary query is not safe: its head variable occurs in no body atom. -/
theorem not_safe_boundary : ¬ boundary.Safe := by
  decide

/-- On the empty database, every one-element tuple is an answer of the boundary query:
assignments range over all of `ℕ` and the empty body is satisfied by each of them. -/
theorem answers_boundary : answers emptyDB boundary = Set.range fun n : ℕ => [n] := by
  ext t
  constructor
  · rintro ⟨σ, -, rfl⟩
    exact ⟨σ 0, rfl⟩
  · rintro ⟨n, rfl⟩
    refine ⟨fun _ => n, ?_, rfl⟩
    intro a ha
    simp [boundary] at ha

/-- The boundary query has infinitely many answers on the empty database. -/
theorem not_finite_answers_boundary : ¬ (answers emptyDB boundary).Finite := by
  rw [answers_boundary]
  intro hfin
  have hinj : Function.Injective (fun n : ℕ => [n]) := by
    intro a b h
    simpa using h
  exact Set.infinite_range_of_injective hinj hfin

/-- The active domain of the empty database for the boundary query is empty. -/
theorem activeDomain_boundary : activeDomain emptyDB boundary = ∅ := by
  decide

/-- The conclusion of `mem_activeDomain_of_mem_answers` fails for the boundary query: an
answer has a value outside the active domain. -/
theorem not_forall_mem_activeDomain_boundary :
    ¬ ∀ t ∈ answers emptyDB boundary, ∀ x ∈ t, x ∈ activeDomain emptyDB boundary := by
  intro h
  have hmem : [0] ∈ answers emptyDB boundary := by
    rw [answers_boundary]
    exact ⟨0, rfl⟩
  have hx := h [0] hmem 0 (by simp)
  rw [activeDomain_boundary] at hx
  simp at hx

/-- Under active-domain semantics the boundary query has no answer on the empty database, so
the two semantics differ on this unsafe query. -/
theorem answersAdom_boundary : answersAdom emptyDB boundary = ∅ := by
  ext t
  constructor
  · rintro ⟨σ, -, hadom, rfl⟩
    have h0 : (0 : ℕ) ∈ boundary.varOrder := by decide
    have hmem := hadom 0 h0
    rw [activeDomain_boundary] at hmem
    simp at hmem
  · intro ht
    simp at ht

/-- The database whose relation `0` holds the facts `R(1, 2)` and `R(3, 4)`. -/
def twoFacts : DB := fun r => if r = 0 then {[1, 2], [3, 4]} else ∅

/-- `Q(x, x, 7) :- R(x, y)`: a repeated head variable and a head constant. -/
def repeated : Query := ⟨[.var 0, .var 0, .const 7], [(0, [.var 0, .var 1])]⟩

/-- `Q(x, x, 7) :- R(x, y)` is safe. -/
theorem safe_repeated : repeated.Safe := by
  decide

/-- The head-variable order of `Q(x, x, 7) :- R(x, y)` lists `x` once. -/
theorem headOrder_repeated : repeated.headOrder = [0] := by
  decide

/-- Head reconstruction repeats the value of `x` and keeps the constant `7`. -/
theorem reconstruct_repeated : repeated.reconstruct [5] = [5, 5, 7] := by
  decide

/-- The active domain contains the values of the facts and the head constant `7`. -/
theorem activeDomain_repeated : activeDomain twoFacts repeated = {1, 2, 3, 4, 7} := by
  decide

/-- The finite answer set, computed over the active domain. -/
theorem answersFin_repeated : answersFin twoFacts repeated = {[1, 1, 7], [3, 3, 7]} := by
  have hvo : repeated.varOrder = [0, 1] := by decide
  have hidx0 : ([0, 1] : List ℕ).idxOf? 0 = some 0 := by decide
  have hidx1 : ([0, 1] : List ℕ).idxOf? 1 = some 1 := by decide
  have hbody : repeated.body = [(0, [.var 0, .var 1])] := rfl
  have h2f : twoFacts 0 = {[1, 2], [3, 4]} := by decide
  have hrec1 : repeated.reconstruct [1] = [1, 1, 7] := by decide
  have hrec3 : repeated.reconstruct [3] = [3, 3, 7] := by decide
  have hadom12 : ∀ x ∈ ([1, 2] : List ℕ), x ∈ activeDomain twoFacts repeated := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> decide
  have hadom34 : ∀ x ∈ ([3, 4] : List ℕ), x ∈ activeDomain twoFacts repeated := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> decide
  ext l
  simp only [answersFin, headVals, satisfyingTuples, Finset.mem_image, Finset.mem_filter,
    mem_tuples, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hv, hmem, hrec⟩
    obtain ⟨w, hsatmem, hmap⟩ := hmem
    obtain ⟨⟨-, -⟩, hsat⟩ := hsatmem
    rw [hvo] at hsat hmap
    rw [headOrder_repeated] at hmap
    simp only [Satisfies] at hsat
    rw [hbody] at hsat
    have he0 : extend [0, 1] w 0 0 = w.getD 0 0 := by simp only [extend, hidx0]
    have he1 : extend [0, 1] w 0 1 = w.getD 1 0 := by simp only [extend, hidx1]
    have h : [extend [0, 1] w 0 0, extend [0, 1] w 0 1] ∈ twoFacts 0 :=
      hsat (0, [.var 0, .var 1]) (by simp)
    rw [he0, he1, h2f, Finset.mem_insert, Finset.mem_singleton] at h
    simp only [List.map_cons, List.map_nil] at hmap
    rw [he0] at hmap
    rcases h with h | h <;> rw [List.cons_eq_cons] at h
    · obtain ⟨hg0, -⟩ := h
      rw [hg0] at hmap
      subst hmap
      rw [hrec1] at hrec
      exact Or.inl hrec.symm
    · obtain ⟨hg0, -⟩ := h
      rw [hg0] at hmap
      subst hmap
      rw [hrec3] at hrec
      exact Or.inr hrec.symm
  · rintro (rfl | rfl)
    · exact ⟨[1], ⟨[1, 2], ⟨⟨by decide, hadom12⟩, by decide⟩, by decide⟩, hrec1⟩
    · exact ⟨[3], ⟨[3, 4], ⟨⟨by decide, hadom34⟩, by decide⟩, by decide⟩, hrec3⟩

/-- The answer set of `Q(x, x, 7) :- R(x, y)` on `twoFacts`, read off `coe_answersFin`. -/
theorem answers_repeated : answers twoFacts repeated = {[1, 1, 7], [3, 3, 7]} := by
  rw [← coe_answersFin safe_repeated, answersFin_repeated]
  simp

/-- `Q(y, x, y) :- R(x, y)`. -/
def swapped : Query := ⟨[.var 1, .var 0, .var 1], [(0, [.var 0, .var 1])]⟩

/-- The head-variable order of `Q(y, x, y) :- R(x, y)` is `[x, y]` (`List.dedup` keeps the last
occurrence of `y`). -/
theorem headOrder_swapped : swapped.headOrder = [0, 1] := by
  decide

/-- Head reconstruction from the values `x = 1, y = 2`. -/
theorem reconstruct_swapped : swapped.reconstruct [1, 2] = [2, 1, 2] := by
  decide

/-- Extending no variable gives the default, even with surplus values. -/
theorem extend_nil_surplus : extend [] [7] 0 42 = 0 := by
  decide

/-- `Q(7) :-`: a constant head and an empty body. -/
def constHead : Query := ⟨[.const 7], []⟩

/-- `Q(7) :-` is safe as this instance: its head mentions no variable. -/
theorem safe_constHead : constHead.Safe := by
  decide

/-- `Q(7) :-` has the single answer `[7]` on the empty database. -/
theorem answers_constHead : answers emptyDB constHead = {[7]} := by
  ext t
  constructor
  · rintro ⟨σ, -, rfl⟩
    simp [constHead, Term.eval]
  · intro ht
    simp only [Set.mem_singleton_iff] at ht
    subst ht
    refine ⟨fun _ => 0, ?_, rfl⟩
    intro a ha
    simp [constHead] at ha

/-- The embedding of the constant-free `Q(x) :- R(y, x)` is safe. -/
theorem safe_ofCQ_example : (ofCQ (⟨[0], [(0, [1, 0])]⟩ : CQ)).Safe := by
  decide

end Cslib.Databases.SafeConjunctiveQueriesTests
