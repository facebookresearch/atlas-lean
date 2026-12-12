/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumTestSetLinkFailuresDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTestSetLinkFailures

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.FaultDetectionDirectedGraphs

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : FaultDetectionDirectedGraphsInstance) :
    minimumTestSetLinkFailuresDec (bitEncode i) = true ↔
      FaultDetectionDirectedGraphs.WellFormed i ∧ MinimumTestSetLinkFailuresFeasible i := by
  simp [minimumTestSetLinkFailuresDec, bitDecode_bitEncode]

/-- When every arc goes from a smaller to a larger vertex, a nonempty chain of arcs does too. -/
private theorem lt_of_transGen {n : ℕ} {G : Digraph (Fin n)} (h : ∀ u v, G.Adj u v → u < v)
    {u v : Fin n} (huv : Relation.TransGen G.Adj u v) : u < v := by
  induction huv with
  | single h' => exact h _ _ h'
  | tail _ h' ih => exact ih.trans (h _ _ h')

/-- A vertex without outgoing arcs reaches only itself. -/
private theorem eq_of_reflTransGen_sink {n : ℕ} {G : Digraph (Fin n)} {v w : Fin n}
    (hv : ∀ u, ¬ G.Adj v u) (h : Relation.ReflTransGen G.Adj v w) : w = v := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨u, hu, -⟩
  · rfl
  · exact absurd hu (hv u)

/-- The path `0 → 1 → 2` with bound `K`. -/
private abbrev p3 (K : ℕ) : FaultDetectionDirectedGraphsInstance := (3, [(0, 1), (1, 2)], K)

/-- The arcs of the path go from smaller to larger vertices. -/
private theorem p3_lt (K : ℕ) (u v : Fin 3) (h : (Graph (p3 K)).Adj u v) : u < v := by
  change ((u : ℕ), (v : ℕ)) ∈ ([(0, 1), (1, 2)] : List (ℕ × ℕ)) at h
  fin_cases u <;> fin_cases v <;> simp_all

/-- The path with bound `K > 0` is a well-formed instance: it has no directed cycle. -/
private theorem p3_wellFormed (K : ℕ) (hK : 0 < K) :
    FaultDetectionDirectedGraphs.WellFormed (p3 K) :=
  ⟨show ([(0, 1), (1, 2)] : List (ℕ × ℕ)).Nodup by decide,
    show ∀ a ∈ ([(0, 1), (1, 2)] : List (ℕ × ℕ)), a.1 < 3 ∧ a.2 < 3 by decide,
    fun v h => lt_irrefl v (lt_of_transGen (p3_lt K) h), hK⟩

/-- The single test from `0` to `1` detects and identifies the single arc `0 → 1`: accepted. -/
example :
    minimumTestSetLinkFailuresDec (bitEncode ((2, [(0, 1)],
        1) : FaultDetectionDirectedGraphsInstance)) = true := by
  have hw : FaultDetectionDirectedGraphs.WellFormed ((2, [(0, 1)],
      1) : FaultDetectionDirectedGraphsInstance) := by
    refine ⟨by decide, by decide, fun v h => lt_irrefl v (lt_of_transGen (fun u w huw => ?_) h), by
      decide⟩
    change ((u : ℕ), (w : ℕ)) ∈ ([(0, 1)] : List (ℕ × ℕ)) at huw
    fin_cases u <;> fin_cases w <;> simp_all
  have hf : MinimumTestSetLinkFailuresFeasible ((2, [(0, 1)],
      1) : FaultDetectionDirectedGraphsInstance) := by
    refine ⟨{(0, 1)}, by simp, by simp, fun a b hab => ⟨⟨(0, 1), by simp, ?_⟩, ?_⟩⟩
    · change ((a : ℕ), (b : ℕ)) ∈ ([(0, 1)] : List (ℕ × ℕ)) at hab
      have : a = 0 ∧ b = 1 := by fin_cases a <;> fin_cases b <;> simp_all
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨.refl, .refl⟩
    · intro a' b' hab' hne
      change ((a : ℕ), (b : ℕ)) ∈ ([(0, 1)] : List (ℕ × ℕ)) at hab
      change ((a' : ℕ), (b' : ℕ)) ∈ ([(0, 1)] : List (ℕ × ℕ)) at hab'
      fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> simp_all
  simp [minimumTestSetLinkFailuresDec, bitDecode_bitEncode, hw, hf]

/-- With one test, both arcs of the path must be detected by that same test, which then cannot
tell them apart: the well-formed bound `1` is rejected. -/
example : FaultDetectionDirectedGraphs.WellFormed (p3 1) ∧
    minimumTestSetLinkFailuresDec (bitEncode (p3 1)) = false := by
  have h : ¬ MinimumTestSetLinkFailuresFeasible (p3 1) := by
    rintro ⟨T, hT, -, hdet⟩
    have h01 : (Graph (p3 1)).Adj 0 1 := by simp [Graph]
    have h12 : (Graph (p3 1)).Adj 1 2 := by simp [Graph]
    obtain ⟨⟨p, hp, hpf⟩, hdist⟩ := hdet 0 1 h01
    obtain ⟨⟨q, hq, hqf⟩, -⟩ := hdet 1 2 h12
    obtain ⟨r, hr, hrf⟩ := hdist 1 2 h12 (by decide)
    have hpr := Finset.card_le_one.mp hT r hr p hp
    have hqr := Finset.card_le_one.mp hT r hr q hq
    subst hpr
    rw [← hqr] at hqf
    exact hrf ⟨fun _ => hqf, fun _ => hpf⟩
  exact ⟨p3_wellFormed 1 one_pos, by simp [minimumTestSetLinkFailuresDec, bitDecode_bitEncode, h]⟩

/-- With two tests, the tests along each arc tell the two arcs of the path apart: from `2`
nothing else is reachable, and nothing reaches `0`. -/
example : MinimumTestSetLinkFailuresFeasible (p3 2) := by
  have sink : ∀ u, ¬ (Graph (p3 2)).Adj 2 u := fun u h => by
    change ((2 : ℕ), (u : ℕ)) ∈ ([(0, 1), (1, 2)] : List (ℕ × ℕ)) at h
    simp at h
  have src : ∀ w, Relation.ReflTransGen (Graph (p3 2)).Adj w 0 → w = 0 := fun w h => by
    rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨u, -, hu⟩
    · rfl
    · change ((u : ℕ), ((0 : Fin 3) : ℕ)) ∈ ([(0, 1), (1, 2)] : List (ℕ × ℕ)) at hu
      simp at hu
  have arcs : ∀ a b : Fin 3, (Graph (p3 2)).Adj a b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by
    intro a b h
    change ((a : ℕ), (b : ℕ)) ∈ ([(0, 1), (1, 2)] : List (ℕ × ℕ)) at h
    fin_cases a <;> fin_cases b <;> simp_all
  have r01 : Relation.ReflTransGen (Graph (p3 2)).Adj 0 1 := .single (by simp [Graph])
  have r12 : Relation.ReflTransGen (Graph (p3 2)).Adj 1 2 := .single (by simp [Graph])
  refine ⟨{(0, 1), (1, 2)}, by decide, by decide, fun a b hab => ?_⟩
  rcases arcs a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨⟨(0, 1), by simp, .refl, .refl⟩, fun a' b' hab' hne => ⟨(0, 1), by simp, ?_⟩⟩
    rcases arcs a' b' hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · exact fun h => absurd (eq_of_reflTransGen_sink sink
        (h.mp (show TestFails (p3 2) (0, 1) 0 1 from ⟨.refl, .refl⟩)).2) (by decide)
  · refine ⟨⟨(1, 2), by simp, .refl, .refl⟩, fun a' b' hab' hne => ⟨(1, 2), by simp, ?_⟩⟩
    rcases arcs a' b' hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h => absurd (src 1
        (h.mp (show TestFails (p3 2) (1, 2) 1 2 from ⟨.refl, .refl⟩)).1) (by decide)
    · exact absurd rfl hne

/-- The bound must be positive: with no arcs the empty test set works, but `K = 0` is
malformed. -/
example : MinimumTestSetLinkFailuresFeasible ((1, [], 0) : FaultDetectionDirectedGraphsInstance) ∧
    ¬ FaultDetectionDirectedGraphs.WellFormed ((1, [], 0) : FaultDetectionDirectedGraphsInstance) :=
  ⟨⟨∅, by simp, by simp, fun a b h => by simp [Graph] at h⟩, fun h => absurd h.2.2.2 (by decide)⟩

/-- A directed cycle is malformed. -/
example :
    ¬ FaultDetectionDirectedGraphs.WellFormed ((2, [(0, 1), (1, 0)],
        1) : FaultDetectionDirectedGraphsInstance) :=
  fun h => h.2.2.1 0 (.tail (.single (by simp [Graph])) (by simp [Graph] : (Graph _).Adj 1 0))

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : minimumTestSetLinkFailuresDec [true] = false := by
  have h : bitDecode (α := FaultDetectionDirectedGraphsInstance) [true] = none := rfl
  simp [minimumTestSetLinkFailuresDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumTestSetLinkFailures
