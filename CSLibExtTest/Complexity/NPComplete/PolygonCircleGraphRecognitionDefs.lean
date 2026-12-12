/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PolygonCircleGraphRecognitionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.PolygonCircleGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PolygonCircleGraphRecognitionInstance) :
    polygonCircleGraphRecognitionDec (bitEncode i) = true ↔ WellFormed i ∧
        PolygonCircleGraphRecognitionFeasible i := by
  simp [polygonCircleGraphRecognitionDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : PolygonCircleGraphRecognitionInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Three points of the unit circle on the right: `(1, 0)` and `(3/5, ±4/5)`. -/
private noncomputable def right : Finset (ℝ × ℝ) := {(1, 0), (3 / 5, 4 / 5), (3 / 5, -4 / 5)}

/-- Their mirror images on the left. -/
private noncomputable def left : Finset (ℝ × ℝ) := {(-1, 0), (-3 / 5, 4 / 5), (-3 / 5, -4 / 5)}

/-- Each polygon has three distinct corners on the unit circle. -/
private theorem right_ok : 3 ≤ right.card ∧ ∀ p ∈ right, p.1 ^ 2 + p.2 ^ 2 = 1 := by
  refine ⟨(Finset.card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩).ge, ?_⟩
  · norm_num [Prod.ext_iff]
  · norm_num [Prod.ext_iff]
  · norm_num [Prod.ext_iff]
  · intro p hp
    simp only [right, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num

/-- The mirrored polygon too. -/
private theorem left_ok : 3 ≤ left.card ∧ ∀ p ∈ left, p.1 ^ 2 + p.2 ^ 2 = 1 := by
  refine ⟨(Finset.card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩).ge, ?_⟩
  · norm_num [Prod.ext_iff]
  · norm_num [Prod.ext_iff]
  · norm_num [Prod.ext_iff]
  · intro p hp
    simp only [left, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num

/-- A half-plane `{p | a ≤ p.1}` is convex. -/
private theorem convex_ge (a : ℝ) : Convex ℝ {p : ℝ × ℝ | a ≤ p.1} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at *
  have e : s * a + t * a = a := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]

/-- A half-plane `{p | p.1 ≤ a}` is convex. -/
private theorem convex_le (a : ℝ) : Convex ℝ {p : ℝ × ℝ | p.1 ≤ a} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at *
  have e : s * a + t * a = a := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]

/-- The right polygon lies in `x ≥ 3/5` and the left one in `x ≤ -3/5`, so they are disjoint. -/
private theorem right_left_disjoint :
    ¬ (convexHull ℝ (right : Set (ℝ × ℝ)) ∩ convexHull ℝ (left : Set (ℝ × ℝ))).Nonempty := by
  rintro ⟨p, hr, hl⟩
  have h₁ : 3 / 5 ≤ p.1 := convexHull_min (fun q hq => by
    simp only [right, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num) (convex_ge _) hr
  have h₂ : p.1 ≤ -3 / 5 := convexHull_min (fun q hq => by
    simp only [left, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num) (convex_le _) hl
  linarith

/-- Two vertices joined by an edge get the same polygon, which meets itself: the decision problem
accepts. -/
example : polygonCircleGraphRecognitionDec (bitEncode ((2, [(0,
    1)]) : PolygonCircleGraphRecognitionInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)]) : PolygonCircleGraphRecognitionInstance) :=
      by unfold WellFormed; decide
  have hf : PolygonCircleGraphRecognitionFeasible ((2, [(0,
      1)]) : PolygonCircleGraphRecognitionInstance) := by
    refine ⟨fun _ => right, fun _ => right_ok, fun u v huv => iff_of_true ?_ ?_⟩
    · rw [graph_adj]
      fin_cases u <;> fin_cases v <;> simp_all
    · exact ⟨(1, 0), subset_convexHull ℝ _ (by simp [right]),
        subset_convexHull ℝ _ (by simp [right])⟩
  simp [polygonCircleGraphRecognitionDec, bitDecode_bitEncode, hw, hf]

/-- Two isolated vertices get the disjoint left and right polygons: the decision problem accepts,
so non-adjacency is read as disjoint polygons. -/
example : polygonCircleGraphRecognitionDec (bitEncode ((2,
    []) : PolygonCircleGraphRecognitionInstance)) = true := by
  have hw : WellFormed ((2, []) : PolygonCircleGraphRecognitionInstance) :=
      by unfold WellFormed; decide
  have hf : PolygonCircleGraphRecognitionFeasible ((2,
      []) : PolygonCircleGraphRecognitionInstance) := by
    refine ⟨![right, left], fun v => ?_, fun u v huv => ?_⟩
    · fin_cases v
      · exact right_ok
      · exact left_ok
    · simp only [graph_adj, List.not_mem_nil, or_self, and_false, false_iff]
      fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · exact right_left_disjoint
      · rw [Set.inter_comm]
        exact right_left_disjoint
      · exact absurd rfl huv
  simp [polygonCircleGraphRecognitionDec, bitDecode_bitEncode, hw, hf]

/-- A polygon needs at least three corners: two antipodal points do not represent a vertex. -/
example : ¬ IsPolygonCircleRepresentation (Graph ((1, []) : PolygonCircleGraphRecognitionInstance))
    (fun _ => ({(1, 0), (-1, 0)} : Finset (ℝ × ℝ))) := by
  rintro ⟨h, -⟩
  have := (h 0).1
  rw [Finset.card_pair (by simp [Prod.ext_iff]; norm_num)] at this
  omega

/-- Corners must lie on the unit circle: `(2, 0)` does not. -/
example : ¬ IsPolygonCircleRepresentation (Graph ((1, []) : PolygonCircleGraphRecognitionInstance))
    (fun _ => ({(2, 0), (-1, 0), (0, 1)} : Finset (ℝ × ℝ))) := by
  rintro ⟨h, -⟩
  have := (h 0).2 (2, 0) (by simp)
  norm_num at this

/-- A repeated edge is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)]) : PolygonCircleGraphRecognitionInstance) :=
    by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : polygonCircleGraphRecognitionDec [true] = false := by
  have h : bitDecode (α := PolygonCircleGraphRecognitionInstance) [true] = none := rfl
  simp [polygonCircleGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.PolygonCircleGraphRecognition
