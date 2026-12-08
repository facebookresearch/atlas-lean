/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DefectiveColoringTwoOnePlanarDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.DefectiveColoringTwoOnePlanar

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DefectiveColoringTwoOnePlanarInstance) :
    defectiveColoringTwoOnePlanarDec (bitEncode i) = true ↔
      WellFormed i ∧ DefectiveColoringTwoOnePlanarFeasible i := by
  simp [defectiveColoringTwoOnePlanarDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : DefectiveColoringTwoOnePlanarInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- The triangle with its first edge listed in both directions. -/
private abbrev triangleDoubled : DefectiveColoringTwoOnePlanarInstance :=
  (3, [(0, 1), (1, 0), (1, 2), (0, 2)])

/-- Both triangle instances draw the complete graph on three vertices. -/
private theorem triangle_graph : Graph triangle = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The doubled triangle draws the same complete graph. -/
private theorem triangleDoubled_graph : Graph triangleDoubled = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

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

/-- On the complete graph on three vertices, the colouring `0, 0, 1` gives every vertex at most
one neighbour of its own colour. -/
private theorem defective_of_top (i : DefectiveColoringTwoOnePlanarInstance) (h3 : i.1 = 3)
    (hG : ∀ u v : Fin i.1, (Graph i).Adj u v ↔ u ≠ v) :
    DefectiveColoringTwoOnePlanarFeasible i := by
  classical
  refine ⟨fun v => if (v : ℕ) = 2 then 1 else 0, fun v => Finset.card_le_one.mpr ?_⟩
  intro a ha b hb
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, hG] at ha hb
  obtain ⟨a, ha'⟩ := a
  obtain ⟨b, hb'⟩ := b
  obtain ⟨v, hv'⟩ := v
  simp only [ne_eq, Fin.mk.injEq] at ha hb ⊢
  split_ifs at ha hb <;> omega

/-- The triangle is planar, and the decision problem accepts it. -/
example : defectiveColoringTwoOnePlanarDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle := ⟨by decide, triangle_graph ▸ top_isPlanar⟩
  have hf : DefectiveColoringTwoOnePlanarFeasible triangle :=
    defective_of_top _ rfl fun u v => by rw [triangle_graph]; exact SimpleGraph.top_adj u v
  simp [defectiveColoringTwoOnePlanarDec, bitDecode_bitEncode, hw, hf]

/-- The doubled triangle is planar and feasible, but its edge list is malformed. -/
example : (Graph triangleDoubled).IsPlanar ∧
    DefectiveColoringTwoOnePlanarFeasible triangleDoubled ∧ ¬ WellFormed triangleDoubled ∧
    defectiveColoringTwoOnePlanarDec (bitEncode triangleDoubled) = false := by
  have hw : ¬ WellFormed triangleDoubled := fun h => absurd h.1 (by decide)
  exact ⟨triangleDoubled_graph ▸ top_isPlanar,
    defective_of_top _ rfl fun u v => by rw [triangleDoubled_graph]; exact SimpleGraph.top_adj u v,
    hw, by simp [defectiveColoringTwoOnePlanarDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a loop. -/
example : ¬ WellFormed ((2, [(1, 1)]) : DefectiveColoringTwoOnePlanarInstance) :=
  fun h => absurd h.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : defectiveColoringTwoOnePlanarDec [true] = false := by
  have h : bitDecode (α := DefectiveColoringTwoOnePlanarInstance) [true] = none := rfl
  simp [defectiveColoringTwoOnePlanarDec, h]

end MetaMathlibExt.Complexity.NPComplete.DefectiveColoringTwoOnePlanar
