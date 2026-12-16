/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.ExactCoverBy3SetsCorrect
public meta import CSLibExt.Computability.Complexity.Karp.ExactCoverBy3Sets

/-! Tests for the 3SAT to EXACT COVER BY 3-SETS reduction. -/

namespace Cslib.Complexity.Karp.ExactCoverBy3SetsTests

open Cslib.CookLevin Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

/-- Feasibility ranges over the finitely many sublists of the triple list. -/
private theorem feasible_iff (i : ExactCoverBy3SetsInstance) :
    ExactCoverBy3SetsFeasible i ↔
      ∃ sub ∈ i.2.sublists, ∀ x < 3 * i.1, ∃ s ∈ sub, x ∈ s ∧ ∀ t ∈ sub, x ∈ t → t = s := by
  simp only [ExactCoverBy3SetsFeasible, List.mem_sublists]
  constructor
  · rintro ⟨sub, hs, h⟩
    refine ⟨sub, hs, fun x hx => ?_⟩
    obtain ⟨s, ⟨hs', hx'⟩, hu⟩ := h x hx
    exact ⟨s, hs', hx', fun t ht hxt => hu t ⟨ht, hxt⟩⟩
  · rintro ⟨sub, hs, h⟩
    refine ⟨sub, hs, fun x hx => ?_⟩
    obtain ⟨s, hs', hx', hu⟩ := h x hx
    exact ⟨s, ⟨hs', hx'⟩, fun t ⟨ht, hxt⟩ => hu t ht hxt⟩

/-- On the code of a formula, the composed decision is 3SAT on that formula. -/
private theorem dec_encodeCNF (φ : CNF) :
    exactCoverBy3SetsDec (reduceX3C (encodeCNF φ)) = true ↔ is3 φ = true ∧ CNFSat φ := by
  rw [exactCoverBy3SetsDec_reduceX3C]
  simp only [sat3Dec, decide_eq_true_eq]
  exact ⟨fun ⟨ψ, h, h3, hs⟩ => encodeCNF_injective h ▸ ⟨h3, hs⟩, fun h => ⟨φ, rfl, h⟩⟩

-- Undecodable input, an empty clause and a clause of four literals go to the fixed
-- no-instance; the empty formula goes to the fixed yes-instance.
#guard reduceX3CData [true] = noX3C
#guard reduceX3CData [] = noX3C
#guard reduceX3CData (encodeCNF []) = yesX3C
#guard reduceX3CData (encodeCNF [[]]) = noX3C
#guard reduceX3CData (encodeCNF [[(0, true)], []]) = noX3C
#guard reduceX3CData (encodeCNF [[(0, true), (1, true), (2, true), (3, true)]]) = noX3C

/-- `x₀`. -/
private def unitφ : CNF := [[(0, true)]]

/-- `x₀ ∧ ¬x₀`. -/
private def contraφ : CNF := [[(0, true)], [(0, false)]]

/-- `x₀ ∨ ¬x₀`. -/
private def tautφ : CNF := [[(0, true), (0, false)]]

/-- `x₀ ∨ x₀`. -/
private def repeatφ : CNF := [[(0, true), (0, true)]]

/-- `y ∧ (¬y ∨ x₇)` with `y = x_{2^40}`: the construction does not depend on the size of the
variable indices. -/
private def hugeφ : CNF := [[(2 ^ 40, true)], [(2 ^ 40, false), (7, true)]]

/-- Three variables with cycles of lengths three, two and one. -/
private def cycleφ : CNF :=
  [[(5, true), (3, false)], [(5, false), (5, true)], [(3, true), (9, false)]]

-- The triples of small formulas: `q = 2L`, and `3L + 2L(L - m)` triples.
#guard reduceX3CData (encodeCNF unitφ) = x3cOfCNF unitφ
#guard x3cOfCNF unitφ = (2, [[0, 2, 5], [0, 2, 4], [1, 3, 5]])
#guard x3cOfCNF contraφ =
  (4, [[0, 4, 9], [1, 4, 8], [2, 6, 9], [1, 5, 11], [0, 5, 10], [3, 7, 10]])
#guard x3cOfCNF tautφ =
  (4, [[0, 4, 9], [1, 4, 8], [2, 6, 9], [1, 5, 11], [0, 5, 10], [2, 6, 10], [3, 7, 8], [3, 7, 9],
    [3, 7, 10], [3, 7, 11]])
#guard x3cOfCNF repeatφ =
  (4, [[0, 4, 9], [1, 4, 8], [2, 6, 9], [1, 5, 11], [0, 5, 10], [2, 6, 11], [3, 7, 8], [3, 7, 9],
    [3, 7, 10], [3, 7, 11]])
#guard reduceX3CData (encodeCNF hugeφ) = x3cOfCNF hugeφ
#guard (x3cOfCNF hugeφ).1 = 6 ∧ (x3cOfCNF hugeφ).2.length = 15

-- The cycles of occurrences of each variable.
#guard (List.range 3).map (nextOcc hugeφ) = [1, 0, 2]
#guard (List.range 6).map (nextOcc cycleφ) = [2, 4, 3, 0, 1, 5]

-- Exact covers found by search over all sublists, independently of the correctness proof.
example : ExactCoverBy3SetsFeasible (x3cOfCNF unitφ) := by
  rw [feasible_iff]
  decide

example : ¬ExactCoverBy3SetsFeasible (x3cOfCNF contraφ) := by
  rw [feasible_iff]
  decide

example : WellFormed (x3cOfCNF hugeφ) := by
  unfold WellFormed
  decide

-- The composed decision on each fixture.
example : exactCoverBy3SetsDec (reduceX3C [true]) = false := by
  rw [exactCoverBy3SetsDec_reduceX3C]
  simp only [sat3Dec, decide_eq_false_iff_not]
  rintro ⟨φ, h, -⟩
  have hd : decodeCNF [true] = none := rfl
  rw [← h, decodeCNF_encodeCNF] at hd
  simp at hd

example : exactCoverBy3SetsDec (reduceX3C (encodeCNF [])) = true :=
  (dec_encodeCNF []).2 ⟨rfl, ⟨fun _ => true, by simp⟩⟩

example : exactCoverBy3SetsDec (reduceX3C (encodeCNF [[]])) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨-, v, hv⟩ := (dec_encodeCNF _).1 h
  obtain ⟨x, b, hxb, -⟩ := hv [] (by simp)
  simp at hxb

example : exactCoverBy3SetsDec
    (reduceX3C (encodeCNF [[(0, true), (1, true), (2, true), (3, true)]])) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have h3 := ((dec_encodeCNF _).1 h).1
  simp [is3] at h3

example : exactCoverBy3SetsDec (reduceX3C (encodeCNF unitφ)) = true :=
  (dec_encodeCNF _).2 ⟨rfl, ⟨fun _ => true, by simp [unitφ]⟩⟩

example : exactCoverBy3SetsDec (reduceX3C (encodeCNF contraφ)) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨-, v, hv⟩ := (dec_encodeCNF _).1 h
  obtain ⟨x, b, hxb, hvx⟩ := hv [(0, true)] (by simp [contraφ])
  obtain ⟨y, c, hyc, hvy⟩ := hv [(0, false)] (by simp [contraφ])
  simp only [List.mem_singleton, Prod.mk.injEq] at hxb hyc
  obtain ⟨rfl, rfl⟩ := hxb
  obtain ⟨rfl, rfl⟩ := hyc
  exact Bool.noConfusion (hvx.symm.trans hvy)

example : exactCoverBy3SetsDec (reduceX3C (encodeCNF tautφ)) = true :=
  (dec_encodeCNF _).2 ⟨rfl, ⟨fun _ => true, by simp [tautφ]⟩⟩

example : exactCoverBy3SetsDec (reduceX3C (encodeCNF repeatφ)) = true :=
  (dec_encodeCNF _).2 ⟨rfl, ⟨fun _ => true, by simp [repeatφ]⟩⟩

example : exactCoverBy3SetsDec (reduceX3C (encodeCNF hugeφ)) = true :=
  (dec_encodeCNF _).2 ⟨rfl, ⟨fun _ => true, by simp [hugeφ]⟩⟩

-- The fixed instances: every element of each universe lies in a triple.
#guard yesX3C = (1, [[0, 1, 2]])
#guard noX3C = (2, [[0, 1, 2], [0, 3, 4], [1, 3, 5]])

end Cslib.Complexity.Karp.ExactCoverBy3SetsTests
