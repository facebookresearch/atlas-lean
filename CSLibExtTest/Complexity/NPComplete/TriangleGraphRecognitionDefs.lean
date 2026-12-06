/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TriangleGraphRecognitionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.TriangleGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TriangleGraphRecognitionInstance) :
    triangleGraphRecognitionDec (bitEncode i) = true ↔
      WellFormed i ∧ TriangleGraphRecognitionFeasible i := by
  simp [triangleGraphRecognitionDec, bitDecode_bitEncode]

open DominatingSetCoTrapezoidGraphs (trapezoid)

/-- The single edge `0 - 1`. -/
private abbrev edge : TriangleGraphRecognitionInstance := (2, [(0, 1)])

/-- Two vertices and no edge. -/
private abbrev empty2 : TriangleGraphRecognitionInstance := (2, [])

/-- A triangle between the lines lies in the vertical strip spanned by its corners. -/
private theorem trapezoid_subset_strip (a b c d lo hi : ℝ) (ha : lo ≤ a ∧ a ≤ hi)
    (hb : lo ≤ b ∧ b ≤ hi) (hc : lo ≤ c ∧ c ≤ hi) (hd : lo ≤ d ∧ d ≤ hi) :
    trapezoid a b c d ⊆ {p | lo ≤ p.1 ∧ p.1 ≤ hi} := by
  apply convexHull_min
  · intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  · exact (convex_Icc lo hi).linear_preimage (LinearMap.fst ℝ ℝ ℝ)

/-- Both vertices of the edge get the triangle with apex `(0, 1)` and base `[0, 1]`; the two
triangles meet, and the decision problem accepts the edge. -/
example : triangleGraphRecognitionDec (bitEncode edge) = true := by
  have hw : WellFormed edge := by unfold WellFormed; decide
  have hf : TriangleGraphRecognitionFeasible edge := by
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1,
      fun _ => ⟨le_rfl, by norm_num, Or.inl rfl⟩, fun u v huv => ?_⟩
    have hadj : (Graph edge).Adj u v := by
      fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
    simp only [hadj, true_iff]
    exact ⟨(0, 1), subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩
  simp [triangleGraphRecognitionDec, bitDecode_bitEncode, hw, hf]

/-- Non-adjacent vertices need disjoint triangles: triangles in the strips `[0, 1]` and
`[5, 6]` represent two non-adjacent vertices. -/
example : TriangleGraphRecognitionFeasible empty2 := by
  refine ⟨fun v => 5 * (v : ℝ), fun v => 5 * (v : ℝ), fun v => 5 * (v : ℝ),
    fun v => 5 * (v : ℝ) + 1, fun _ => ⟨le_rfl, by linarith, Or.inl rfl⟩, fun u v huv => ?_⟩
  have hna : ¬ (Graph empty2).Adj u v := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  simp only [hna, false_iff, Set.not_nonempty_iff_eq_empty]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hu hv
  have h1 := trapezoid_subset_strip _ _ _ _ (5 * (u : ℝ)) (5 * (u : ℝ) + 1)
    ⟨le_rfl, by linarith⟩ ⟨le_rfl, by linarith⟩ ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ hu
  have h2 := trapezoid_subset_strip _ _ _ _ (5 * (v : ℝ)) (5 * (v : ℝ) + 1)
    ⟨le_rfl, by linarith⟩ ⟨le_rfl, by linarith⟩ ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ hv
  simp only [Set.mem_ofPred_eq] at h1 h2
  fin_cases u <;> fin_cases v <;> simp_all <;> linarith

/-- Malformed: a self-loop. The graph drops it, leaving one vertex, so the feasibility predicate
accepts the instance; `WellFormed` rejects it. -/
example : TriangleGraphRecognitionFeasible ((1, [(0, 0)]) : TriangleGraphRecognitionInstance) ∧
    triangleGraphRecognitionDec
      (bitEncode ((1, [(0, 0)]) : TriangleGraphRecognitionInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)]) : TriangleGraphRecognitionInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1,
      fun _ => ⟨le_rfl, by norm_num, Or.inl rfl⟩, fun u v h => absurd (Subsingleton.elim u v) h⟩,
    by simp [triangleGraphRecognitionDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : triangleGraphRecognitionDec [true] = false := by
  have h : bitDecode (α := TriangleGraphRecognitionInstance) [true] = none := rfl
  simp [triangleGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.TriangleGraphRecognition
