/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OutTreeUnitParallelBatchingMaxLatenessDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.OutTreeUnitParallelBatchingMaxLateness

open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open UnitFlowShopOutTreeMaxLateness (toInt)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : OutTreeUnitParallelBatchingMaxLatenessInstance) :
    outTreeUnitParallelBatchingMaxLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ OutTreeUnitParallelBatchingMaxLatenessFeasible i := by
  simp [outTreeUnitParallelBatchingMaxLatenessDec, bitDecode_bitEncode]

/-- An instance from its batch capacity, arcs, due dates and bound. -/
private abbrev mk (b : ℕ) (arcs d : List (ℕ × ℕ)) (K : ℕ × ℕ) :
    OutTreeUnitParallelBatchingMaxLatenessInstance := (b, arcs, d, K)

/-- A due date or bound `(a, b)` stands for `a - b`. -/
example : toInt (0, 1) = -1 ∧ toInt (3, 1) = 2 := by decide

/-- A path along the arcs starts with an arc, so its first job starts some arc. -/
private theorem start_of_path {n : ℕ} {A : List (ℕ × ℕ)} {a c : Fin n}
    (h : Relation.TransGen (Prec A) a c) : ∃ b : Fin n, ((a : ℕ), (b : ℕ)) ∈ A := by
  obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.1 h
  exact ⟨b, hb⟩

/-- A path along the arcs ends with an arc, so its last job ends some arc. -/
private theorem end_of_path {n : ℕ} {A : List (ℕ × ℕ)} {a c : Fin n}
    (h : Relation.TransGen (Prec A) a c) : ∃ b : Fin n, ((b : ℕ), (c : ℕ)) ∈ A := by
  obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.1 h
  exact ⟨b, hb⟩

/-- Arcs that increase the job index admit no cycle. -/
private theorem acyclic_of_lt {n : ℕ} (A : List (ℕ × ℕ)) (h : ∀ a ∈ A, a.1 < a.2) (j : Fin n) :
    ¬ Relation.TransGen (Prec A) j j := by
  have key : ∀ a b : Fin n, Relation.TransGen (Prec A) a b → (a : ℕ) < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact fun hj => lt_irrefl _ (key j j hj)

/-- The two jobs at batches `0` and `1` never share a batch. -/
private theorem two_batches (u : ℕ) :
    (Finset.univ.filter fun t : Fin 2 => ![0, 1] t = u).card ≤ 1 := by
  rcases (show u = 0 ∨ u = 1 ∨ 2 ≤ u by omega) with rfl | rfl | hu
  · decide
  · decide
  · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ => ?_)).trans_le
      (Nat.zero_le _)
    fin_cases t <;> simp <;> omega

/-- The arc `0 → 1` on two jobs with capacity `1` is a well-formed out-tree instance. -/
private theorem chain_wf (d : List (ℕ × ℕ)) (K : ℕ × ℕ) (hd : d.length = 2) :
    WellFormed (mk 1 [(0, 1)] d K) := by
  refine ⟨Nat.one_pos, by simp [hd], ⟨by simp [hd], acyclic_of_lt _ (by simp)⟩,
    fun k a b ha hb => ?_⟩
  obtain ⟨x, hx⟩ := start_of_path ha.1
  obtain ⟨y, hy⟩ := start_of_path hb.1
  simp at hx hy
  exact Fin.ext (by omega)

/-- The chain runs in batches `0` and `1` and meets due dates `1` and `2` with lateness `0`:
accepted. -/
example : outTreeUnitParallelBatchingMaxLatenessDec
    (bitEncode (mk 1 [(0, 1)] [(1, 0), (2, 0)] (0, 0))) = true := by
  have hf : OutTreeUnitParallelBatchingMaxLatenessFeasible (mk 1 [(0, 1)] [(1, 0), (2, 0)] (0,
      0)) :=
    ⟨![0, 1], two_batches, by unfold Prec; decide, by decide⟩
  simp [outTreeUnitParallelBatchingMaxLatenessDec, bitDecode_bitEncode,
    chain_wf [(1, 0), (2, 0)] (0, 0) rfl, hf]

/-- With capacity `1` the two jobs take different batches, so one completes at `2` or later,
after its due date `1`: the well-formed instance is rejected. -/
example : WellFormed (mk 1 [(0, 1)] [(1, 0), (1, 0)] (0, 0)) ∧
    outTreeUnitParallelBatchingMaxLatenessDec
      (bitEncode (mk 1 [(0, 1)] [(1, 0), (1, 0)] (0, 0))) = false := by
  have hf : ¬ OutTreeUnitParallelBatchingMaxLatenessFeasible
      (mk 1 [(0, 1)] [(1, 0), (1, 0)] (0, 0)) := by
    rintro ⟨σ, -, hP, hL⟩
    have p := hP 0 1 (by simp [Prec])
    have l := hL 1
    simp [toInt] at p l
    omega
  exact ⟨chain_wf [(1, 0), (1, 0)] (0, 0) rfl, by
    simp [outTreeUnitParallelBatchingMaxLatenessDec, bitDecode_bitEncode, hf]⟩

/-- Without arcs, capacity `1` still forces two batches: one of two jobs due at `1` is late. -/
example : ¬ OutTreeUnitParallelBatchingMaxLatenessFeasible (mk 1 [] [(1, 0), (1, 0)] (0, 0)) := by
  rintro ⟨σ, hcap, -, hL⟩
  have l0 := hL 0
  have l1 := hL 1
  simp [toInt] at l0 l1
  have hall : (Finset.univ.filter fun t => σ t = 0) = Finset.univ := by
    ext t; fin_cases t <;> simp [l0, l1]
  have := hcap 0
  rw [hall] at this
  simp at this

/-- Capacity `2` puts both jobs in batch `0` on time, but the restriction needs `b < n = 2`. -/
example : OutTreeUnitParallelBatchingMaxLatenessFeasible (mk 2 [] [(1, 0), (1, 0)] (0, 0)) ∧
    ¬ WellFormed (mk 2 [] [(1, 0), (1, 0)] (0, 0)) :=
  ⟨⟨fun _ => 0, fun u => (Finset.card_le_univ _).trans (by simp), by unfold Prec; decide,
    by decide⟩, fun h => absurd h.2.1 (by decide)⟩

/-- Job `2` with the two immediate predecessors `0` and `1` is no out-tree: malformed, although
two batches of capacity `2` meet the due dates. -/
example : OutTreeUnitParallelBatchingMaxLatenessFeasible
      (mk 2 [(0, 2), (1, 2)] [(9, 0), (9, 0), (9, 0)] (0, 0)) ∧
    ¬ WellFormed (mk 2 [(0, 2), (1, 2)] [(9, 0), (9, 0), (9, 0)] (0, 0)) := by
  refine ⟨⟨![0, 0, 1], fun u => ?_, by unfold Prec; decide, by decide⟩, fun h => ?_⟩
  · exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
      (by
        rcases (show u = 0 ∨ u = 1 ∨ 2 ≤ u by omega) with rfl | rfl | hu
        · decide
        · decide
        · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ => ?_)).trans_le
            (Nat.zero_le _)
          fin_cases t <;> simp <;> omega)
  · have hi : ∀ a : Fin 3, a ≠ 2 → ImmediatePredecessor [(0, 2), (1, 2)] a 2 := fun a ha =>
      ⟨Relation.TransGen.single (by fin_cases a <;> simp_all [Prec]), fun c ⟨hac, hc⟩ => by
        obtain ⟨x, hx⟩ := start_of_path hc
        obtain ⟨y, hy⟩ := end_of_path hac
        simp at hx hy
        omega⟩
    exact absurd (h.2.2.2 2 0 1 (hi 0 (by decide)) (hi 1 (by decide))) (by decide)

/-- A self-loop arc is a cycle, so it is malformed. -/
example : ¬ WellFormed (mk 1 [(0, 0)] [(1, 0), (1, 0)] (0, 0)) := fun h =>
  h.2.2.1.2 0 (Relation.TransGen.single (by simp [Prec]))

/-- A lone continuation bit is a truncated instance encoding. -/
example : outTreeUnitParallelBatchingMaxLatenessDec [true] = false := by
  have h : bitDecode (α := OutTreeUnitParallelBatchingMaxLatenessInstance) [true] = none := rfl
  simp [outTreeUnitParallelBatchingMaxLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.OutTreeUnitParallelBatchingMaxLateness
