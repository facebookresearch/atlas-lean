/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BZeroCPGRecognitionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.BZeroCPGRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : BZeroCPGRecognitionInstance) :
    bZeroCPGRecognitionDec (bitEncode i) = true ↔ WellFormed i ∧ BZeroCPGRecognitionFeasible i := by
  simp [bZeroCPGRecognitionDec, bitDecode_bitEncode]

open ThreeColorabilityB0CPG (IsB0CPG IsB0CPGRepresentation gridPoint gridPath pathInterior)

/-- One vertex is a `B_0`-CPG graph: its path is the segment from `(0, 0)` to `(1, 0)`. -/
private theorem one_feasible (es : List (ℕ × ℕ)) :
    BZeroCPGRecognitionFeasible ((1, es) : BZeroCPGRecognitionInstance) :=
  ⟨fun _ => (0, 0), fun _ => (1, 0), fun _ => ⟨by simp, Or.inr rfl⟩,
    fun u v h => absurd (Subsingleton.elim u v) h, fun u v h => absurd (Subsingleton.elim u v) h⟩

/-- The points of the segment from `(a, 0)` to `(a + 1, 0)` have second coordinate `0` and first
coordinate between `a` and `a + 1`. -/
private theorem mem_unit_segment {a : ℤ} {p : ℝ × ℝ}
    (h : p ∈ segment ℝ (gridPoint (a, 0)) (gridPoint (a + 1, 0))) :
    (a : ℝ) ≤ p.1 ∧ p.1 ≤ a + 1 ∧ p.2 = 0 := by
  rw [segment_eq_image] at h
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := h
  simp only [gridPoint, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Int.cast_add, Int.cast_one,
    Int.cast_zero, mul_zero, add_zero]
  exact ⟨by nlinarith, by nlinarith, trivial⟩

/-- The path of vertex `v` in the representation of the edge: the segment from `(v, 0)` to
`(v + 1, 0)`. -/
private abbrev edgeA (v : Fin 2) : ℤ × ℤ := ((v : ℤ), 0)

/-- The other end of the path of vertex `v`. -/
private abbrev edgeB (v : Fin 2) : ℤ × ℤ := ((v : ℤ) + 1, 0)

/-- The single edge `0 - 1` is a `B_0`-CPG graph: the segments `[(0, 0), (1, 0)]` and
`[(1, 0), (2, 0)]` meet only at the shared endpoint `(1, 0)`. -/
private theorem edge_feasible :
    BZeroCPGRecognitionFeasible ((2, [(0, 1)]) : BZeroCPGRecognitionInstance) := by
  have hadj : ∀ u v : Fin 2, u ≠ v →
      (Graph ((2, [(0, 1)]) : BZeroCPGRecognitionInstance)).Adj u v := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨edgeA, edgeB, fun v => ⟨by simp, Or.inr rfl⟩, fun u v huv => ?_, fun u v huv => ?_⟩
  · rw [Set.disjoint_left]
    rintro p ⟨hu, hu'⟩ ⟨hv, hv'⟩
    have hu2 := mem_unit_segment hu
    have hv2 := mem_unit_segment hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, gridPoint, Prod.ext_iff]
      at hu' hv'
    have hne : (u : ℤ) ≠ v := fun h => huv (Fin.ext (by exact_mod_cast h))
    have hu3 : (u : ℤ) < 2 := by exact_mod_cast u.isLt
    have hv3 : (v : ℤ) < 2 := by exact_mod_cast v.isLt
    rcases lt_or_gt_of_ne hne with h | h
    · have : (u : ℤ) + 1 ≤ v := h
      have hc : ((u : ℤ) : ℝ) + 1 ≤ ((v : ℤ) : ℝ) := by exact_mod_cast this
      have hp : p.1 = ((v : ℤ) : ℝ) := by linarith [hu2.2.1, hv2.1]
      exact hv'.1 ⟨hp, by simp [hv2.2.2]⟩
    · have : (v : ℤ) + 1 ≤ u := h
      have hc : ((v : ℤ) : ℝ) + 1 ≤ ((u : ℤ) : ℝ) := by exact_mod_cast this
      have hp : p.1 = ((u : ℤ) : ℝ) := by linarith [hv2.2.1, hu2.1]
      exact hu'.1 ⟨hp, by simp [hu2.2.2]⟩
  · refine iff_of_true (hadj u v huv) ?_
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact ⟨(1, 0), right_mem_segment _ _ _, left_mem_segment _ _ _, by simp⟩
    · exact ⟨(1, 0), left_mem_segment _ _ _, right_mem_segment _ _ _, by simp⟩
    · exact absurd rfl huv

/-- The decision problem accepts the encoding of the single edge. -/
example : bZeroCPGRecognitionDec (bitEncode ((2, [(0, 1)]) : BZeroCPGRecognitionInstance)) =
    true := by
  have hw : WellFormed ((2, [(0, 1)]) : BZeroCPGRecognitionInstance) := by
    unfold WellFormed; decide
  simp [bZeroCPGRecognitionDec, bitDecode_bitEncode, hw, edge_feasible]

/-- Paths must not bend: a segment from `(0, 0)` to `(1, 1)` is neither horizontal nor
vertical, and a path from a point to itself is not allowed. -/
example : ¬ (((0 : ℤ), (0 : ℤ)) ≠ (1, 1) ∧ ((0 : ℤ) = 1 ∨ (0 : ℤ) = 1)) ∧
    ¬ (((0 : ℤ), (0 : ℤ)) ≠ (0, 0)) := by
  decide

/-- Adjacency is exactly touching: with the edge's segments, two vertices of the graph with no
edge are not represented, since their segments touch at `(1, 0)`. -/
example : ¬ IsB0CPGRepresentation (Graph ((2, []) : BZeroCPGRecognitionInstance)) edgeA edgeB := by
  rintro ⟨-, -, h⟩
  have := (h 0 1 (by decide)).2 ⟨(1, 0), right_mem_segment _ _ _, left_mem_segment _ _ _, by simp⟩
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this

/-- Malformed: a self-loop. The graph drops it, so one vertex remains, which is a `B_0`-CPG
graph; `WellFormed` is what rejects the instance. -/
example : BZeroCPGRecognitionFeasible ((1, [(0, 0)]) : BZeroCPGRecognitionInstance) ∧
    bZeroCPGRecognitionDec
      (bitEncode ((1, [(0, 0)]) : BZeroCPGRecognitionInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)]) : BZeroCPGRecognitionInstance) := by
    unfold WellFormed; decide
  exact ⟨one_feasible _, by simp [bZeroCPGRecognitionDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the edge listed in both orientations. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)]) : BZeroCPGRecognitionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : bZeroCPGRecognitionDec [true] = false := by
  have h : bitDecode (α := BZeroCPGRecognitionInstance) [true] = none := rfl
  simp [bZeroCPGRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.BZeroCPGRecognition
