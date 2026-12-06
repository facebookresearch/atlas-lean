/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetThicknessDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetThickness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open DominatingSet (DominatingSetInstance Graph DominatingSetFeasible)
open GraphThickness (GraphThicknessFeasible edgeClass)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : DominatingSetInstance) :
    dominatingSetThicknessDec k (bitEncode i) = true ↔
      WellFormed k i ∧ DominatingSetFeasible i := by
  simp [dominatingSetThicknessDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : DominatingSetInstance := (3, [(0, 1), (1, 2), (0, 2)], 1)

/-- The triangle is drawn with its corners at `(0, 0)`, `(1, 0)` and `(0, 1)`; two different
sides meet only in their common corner. -/
private theorem top_isPlanar : (⊤ : SimpleGraph (Fin 3)).IsPlanar := by
  right
  refine ⟨![(0, 0), (1, 0), (0, 1)], ?_, ?_, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  · intro v w h
    fin_cases v <;> fin_cases w <;> simp_all
  · intro v w x y h₁ h₂ hne p hp
    obtain ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩ := hp
    fin_cases v <;> fin_cases w <;> fin_cases x <;> fin_cases y <;>
      simp at h₁ h₂ hx hy hx' hy' ⊢ <;>
      first
      | exact absurd rfl hne
      | exact absurd (Set.pair_comm _ _) hne
      | (have e : p = (0, 0) := Prod.ext (by linarith) (by linarith)
         simp [e])
      | (have e : p = (1, 0) := Prod.ext (by linarith) (by linarith)
         simp [e])
      | (have e : p = (0, 1) := Prod.ext (by linarith) (by linarith)
         simp [e])

/-- With one layer every edge is in it, so the triangle has thickness `1`. -/
private theorem triangle_thickness : GraphThicknessFeasible (withThickness 1 triangle) := by
  refine ⟨fun _ => ⟨0, by decide⟩, fun c => ?_⟩
  have hc : edgeClass (withThickness 1 triangle) (fun _ => ⟨0, by decide⟩) c =
      [(0, 1), (1, 2), (0, 2)] := by
    fin_cases c; decide
  have htop : Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤ := by
    ext u v
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
    fin_cases u <;> fin_cases v <;> decide
  rw [hc]
  exact htop ▸ top_isPlanar

/-- The triangle has thickness `1` and one vertex dominates it: accepted for `k = 1`. -/
example : dominatingSetThicknessDec 1 (bitEncode triangle) = true := by
  have hw : WellFormed 1 triangle :=
    ⟨by unfold DominatingSet.WellFormed; decide, triangle_thickness, by decide, by decide⟩
  have hf : DominatingSetFeasible triangle :=
    ⟨{0}, by decide, fun v => by
      fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]⟩
  simp [dominatingSetThicknessDec, bitDecode_bitEncode, hw, hf]

/-- Two isolated vertices have thickness `1` (the empty layer is planar), but one vertex does
not dominate them: the well-formed instance is rejected for `k = 1`. -/
example : dominatingSetThicknessDec 1
    (bitEncode ((2, [], 1) : DominatingSetInstance)) = false := by
  have hthick : GraphThicknessFeasible (withThickness 1 ((2, [], 1) : DominatingSetInstance)) := by
    refine ⟨fun e => e.elim0, fun c => Or.inr ⟨fun v => ((v : ℕ), 0), fun a b h => ?_,
      fun v w h => ?_, fun v w x y h => ?_⟩⟩
    · simp only [Prod.mk.injEq, Nat.cast_inj, and_true] at h; exact Fin.ext h
    all_goals
      simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
      exact absurd h.2 (by simp [edgeClass, withThickness])
  have hw : WellFormed 1 ((2, [], 1) : DominatingSetInstance) :=
    ⟨by unfold DominatingSet.WellFormed; decide, hthick, by decide, by decide⟩
  have hf : ¬ DominatingSetFeasible ((2, [], 1) : DominatingSetInstance) := by
    rintro ⟨S, hS, hdom⟩
    have mem : ∀ v : Fin 2, v ∈ S := fun v => by
      rcases hdom v with h | ⟨u, -, hu⟩
      · exact h
      · simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hu
    have := Finset.card_le_card (fun v _ => mem v : (Finset.univ : Finset (Fin 2)) ⊆ S)
    simp at this hS
    omega
  simp [dominatingSetThicknessDec, bitDecode_bitEncode, hw, hf]

/-- One vertex dominates the single edge `{0, 1}`, but with zero layers the edge has nowhere to
go: the thickness clause rejects it for `k = 0`. -/
example : DominatingSetFeasible ((2, [(0, 1)], 1) : DominatingSetInstance) ∧
    ¬ WellFormed 0 ((2, [(0, 1)], 1) : DominatingSetInstance) := by
  refine ⟨⟨{0}, by decide, fun v => by
    fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]⟩, ?_⟩
  rintro ⟨-, ⟨f, -⟩, -⟩
  exact (f ⟨0, by decide⟩).elim0

/-- The bound must satisfy `0 < K ≤ n`. -/
example : ¬ WellFormed 1 ((3, [(0, 1), (1, 2), (0, 2)], 0) : DominatingSetInstance) ∧
    ¬ WellFormed 1 ((3, [(0, 1), (1, 2), (0, 2)], 4) : DominatingSetInstance) :=
  ⟨fun h => absurd h.2.2.1 (by decide), fun h => absurd h.2.2.2 (by decide)⟩

/-- A repeated edge is malformed for the underlying DOMINATING SET instance. -/
example : ¬ WellFormed 1 ((2, [(0, 1), (0, 1)], 1) : DominatingSetInstance) := fun h =>
  absurd h.1 (by unfold DominatingSet.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (k : ℕ) : dominatingSetThicknessDec k [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [dominatingSetThicknessDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetThickness
