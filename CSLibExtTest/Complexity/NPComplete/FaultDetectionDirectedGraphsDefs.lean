/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FaultDetectionDirectedGraphsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.FaultDetectionDirectedGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : FaultDetectionDirectedGraphsInstance) :
    faultDetectionDirectedGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ FaultDetectionDirectedGraphsFeasible i := by
  simp [faultDetectionDirectedGraphsDec, bitDecode_bitEncode]

/-- A vertex without out-arcs reaches only itself. -/
private theorem reach_sink {n : ℕ} {A : List (ℕ × ℕ)} {v x : Fin n}
    (h : Relation.ReflTransGen (fun u w : Fin n => ((u : ℕ), (w : ℕ)) ∈ A) v x)
    (hv : ∀ w : Fin n, ((v : ℕ), (w : ℕ)) ∉ A) : x = v := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hc, -⟩
  · exact h.symm
  · exact absurd hc (hv c)

/-- The arc `0 → 1` and the bound `K`. -/
private abbrev arc (K : ℕ) : FaultDetectionDirectedGraphsInstance := (2, [(0, 1)], K)

/-- The out-star `0 → 1`, `0 → 2` and the bound `K`. -/
private abbrev fork (K : ℕ) : FaultDetectionDirectedGraphsInstance := (3, [(0, 1), (0, 2)], K)

/-- One test from the source `0` to the sink `1` covers both vertices. -/
private theorem arc_feasible : FaultDetectionDirectedGraphsFeasible (arc 1) := by
  refine ⟨{(0, 1)}, by simp, fun p hp => ?_, fun v => ⟨(0, 1), by simp, ?_⟩⟩
  · simp only [Finset.mem_singleton] at hp
    subst hp
    exact ⟨fun u h => by
      change ((u : ℕ), (0 : ℕ)) ∈ [(0, 1)] at h
      simp at h, fun u h => by
      change ((1 : ℕ), (u : ℕ)) ∈ [(0, 1)] at h
      simp at h⟩
  · have h01 : (Graph (arc 1)).Adj 0 1 := show ((0 : ℕ), (1 : ℕ)) ∈ [(0, 1)] by simp
    fin_cases v
    · exact ⟨.refl, .single h01⟩
    · exact ⟨.single h01, .refl⟩

/-- The two sinks `1` and `2` each need their own test, two tests over the bound `1`. -/
private theorem fork_infeasible : ¬ FaultDetectionDirectedGraphsFeasible (fork 1) := by
  rintro ⟨T, hcard, -, hcov⟩
  obtain ⟨p, hp, -, h1⟩ := hcov 1
  obtain ⟨q, hq, -, h2⟩ := hcov 2
  have e1 : p.2 = 1 := reach_sink (A := [(0, 1), (0, 2)]) h1 (fun w => by simp)
  have e2 : q.2 = 2 := reach_sink (A := [(0, 1), (0, 2)]) h2 (fun w => by simp)
  have hpq : p ≠ q := fun h => by
    rw [h] at e1
    rw [e1] at e2
    exact absurd e2 (by decide)
  have hsub : ({p, q} : Finset _) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hpq] at this
  change _ ≤ 1 at hcard
  omega

/-- Arcs that all go from a smaller to a larger vertex form no cycle. -/
private theorem acyclic_of_increasing {n : ℕ} (A : List (ℕ × ℕ)) (h : ∀ a ∈ A, a.1 < a.2)
    (v : Fin n) : ¬ Relation.TransGen (fun u w : Fin n => ((u : ℕ), (w : ℕ)) ∈ A) v v := by
  intro hc
  have key : ∀ a b : Fin n, Relation.TransGen (fun u w : Fin n => ((u : ℕ), (w : ℕ)) ∈ A) a b →
      (a : ℕ) < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact lt_irrefl _ (key _ _ hc)

/-- The decision problem accepts the encoding of `arc 1`. -/
example : faultDetectionDirectedGraphsDec (bitEncode (arc 1)) = true := by
  have hw : WellFormed (arc 1) :=
    ⟨by decide, by decide, acyclic_of_increasing (n := 2) _ (by decide), by decide⟩
  simp [faultDetectionDirectedGraphsDec, bitDecode_bitEncode, hw, arc_feasible]

/-- It rejects the encoding of the well-formed instance `fork 1`. -/
example : WellFormed (fork 1) ∧
    faultDetectionDirectedGraphsDec (bitEncode (fork 1)) = false :=
  ⟨⟨by decide, by decide, acyclic_of_increasing (n := 3) _ (by decide), by decide⟩, by
    simp [faultDetectionDirectedGraphsDec, bitDecode_bitEncode, fork_infeasible]⟩

/-- With the bound `2` the two tests `(0, 1)` and `(0, 2)` are allowed. -/
example : FaultDetectionDirectedGraphsFeasible (fork 2) := by
  have h01 : (Graph (fork 2)).Adj 0 1 := show ((0 : ℕ), (1 : ℕ)) ∈ [(0, 1), (0, 2)] by simp
  have h02 : (Graph (fork 2)).Adj 0 2 := show ((0 : ℕ), (2 : ℕ)) ∈ [(0, 1), (0, 2)] by simp
  refine ⟨{(0, 1), (0, 2)}, by decide, fun p hp => ?_, fun v => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      exact ⟨fun u h => by
        change ((u : ℕ), (0 : ℕ)) ∈ [(0, 1), (0, 2)] at h
        simp at h, fun u h => by
        change ((_ : ℕ), (u : ℕ)) ∈ [(0, 1), (0, 2)] at h
        simp at h⟩
  · fin_cases v
    · exact ⟨(0, 1), by simp, .refl, .single h01⟩
    · exact ⟨(0, 1), by simp, .single h01, .refl⟩
    · exact ⟨(0, 2), by simp, .single h02, .refl⟩

/-- Malformed: the bound `K = 0` with no vertices. No test is needed, so the feasibility
predicate alone accepts the instance. -/
example : FaultDetectionDirectedGraphsFeasible (0, [], 0) ∧
    ¬ WellFormed ((0, [], 0) : FaultDetectionDirectedGraphsInstance) :=
  ⟨⟨∅, by simp, fun p hp => by simp at hp, fun v => v.elim0⟩, fun h => absurd h.2.2.2 (by decide)⟩

/-- Malformed: the cycle `0 → 1 → 0`. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : FaultDetectionDirectedGraphsInstance) :=
  fun h => h.2.2.1 0 (.tail (b := 1) (.single (show ((0 : ℕ), (1 : ℕ)) ∈ [(0, 1), (1, 0)] by simp))
    (show ((1 : ℕ), (0 : ℕ)) ∈ [(0, 1), (1, 0)] by simp))

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : faultDetectionDirectedGraphsDec [true] = false := by
  have h : bitDecode (α := FaultDetectionDirectedGraphsInstance) [true] = none := rfl
  simp [faultDetectionDirectedGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.FaultDetectionDirectedGraphs
