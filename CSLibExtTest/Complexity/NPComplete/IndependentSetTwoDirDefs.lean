/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetTwoDirDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoDir

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)
open SegmentIntersectionClique (Seg toPoint segPoints)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TriangleFreeIndependentSetInstance) :
    independentSetTwoDirDec (bitEncode i) = true ↔
      WellFormed i ∧ TriangleFreeIndependentSetFeasible i := by
  simp [independentSetTwoDirDec, bitDecode_bitEncode]

private theorem adj_iff (i : TriangleFreeIndependentSetInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

private instance (i : TriangleFreeIndependentSetInstance) : DecidableRel (Graph i).Adj :=
  fun u v => decidable_of_iff _ (adj_iff i u v).symm

/-- A finset with no two adjacent members is independent. -/
private theorem indep_of (i : TriangleFreeIndependentSetInstance) (s : Finset (Fin i.1))
    (h : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ (Graph i).Adj u v) :
    (Graph i).IsIndepSet (s : Set (Fin i.1)) :=
  fun u hu v hv huv => h u hu v hv huv


/-- With `K ≥ n` an independent set must be every vertex, so one edge makes the instance
infeasible. -/
private theorem not_feasible_of_adj (i : TriangleFreeIndependentSetInstance) (hK : i.1 ≤ i.2.2)
    (u v : Fin i.1) (h : (Graph i).Adj u v) : ¬ TriangleFreeIndependentSetFeasible i := by
  rintro ⟨s, hs, hind⟩
  have hc : s.card = Fintype.card (Fin i.1) :=
    le_antisymm (Finset.card_le_univ s) (by rw [Fintype.card_fin]; omega)
  have hu : s = Finset.univ := Finset.eq_univ_of_card s hc
  exact hind (by simp [hu]) (by simp [hu]) h.ne h

/-- A point of a segment, given by its parameter `t`. -/
private theorem mem_seg (σ : Seg) (t : ℝ) (p : ℝ × ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hx : p.1 = (toPoint σ.1).1 + t * ((toPoint σ.2).1 - (toPoint σ.1).1))
    (hy : p.2 = (toPoint σ.1).2 + t * ((toPoint σ.2).2 - (toPoint σ.1).2)) :
    p ∈ segPoints σ :=
  ⟨t, h0, h1, hx, hy⟩

/-- On a horizontal segment every point has the endpoints' `y`-coordinate. -/
private theorem seg_y (σ : Seg) {p : ℝ × ℝ} (hp : p ∈ segPoints σ)
    (h : (toPoint σ.1).2 = (toPoint σ.2).2) : p.2 = (toPoint σ.1).2 := by
  obtain ⟨t, -, -, -, hy⟩ := hp
  rw [hy, h, sub_self, mul_zero, add_zero]

/-- The path `0 - 1 - 2` with bound `K = 2`. -/
private abbrev p3 : TriangleFreeIndependentSetInstance :=
  (3, [(0, 1), (1, 2)], 2)

/-- The path `0 - 1 - 2` with bound `K = 3`. -/
private abbrev p3Three : TriangleFreeIndependentSetInstance :=
  (3, [(0, 1), (1, 2)], 3)

/-- Segments for the path: `0` from `(0, 0)` to `(2, 0)`, `1` from `(1, 0)` to `(1, 2)`, `2` from
`(0, 2)` to `(2, 2)`. Each coordinate `p - q` is written as the pair `(p, q)`. -/
private def rep : Fin 3 → Seg :=
  ![(((0, 0), (0, 0)), ((2, 0), (0, 0))), (((1, 0), (0, 0)), ((1, 0), (2, 0))),
    (((0, 0), (2, 0)), ((2, 0), (2, 0)))]

/-- The segments of `0` and `1` meet at `(1, 0)`. -/
private theorem meet01 : (segPoints (rep 0) ∩ segPoints (rep 1)).Nonempty :=
  ⟨(1, 0), mem_seg _ (1 / 2) _ (by norm_num) (by norm_num)
      (by norm_num [rep, toPoint, RayIntersectionClique.toInt])
      (by norm_num [rep, toPoint, RayIntersectionClique.toInt]),
    mem_seg _ 0 _ le_rfl zero_le_one (by norm_num [rep, toPoint, RayIntersectionClique.toInt])
      (by norm_num [rep, toPoint, RayIntersectionClique.toInt])⟩

/-- The segments of `1` and `2` meet at `(1, 2)`. -/
private theorem meet12 : (segPoints (rep 1) ∩ segPoints (rep 2)).Nonempty :=
  ⟨(1, 2), mem_seg _ 1 _ zero_le_one le_rfl
      (by norm_num [rep, toPoint, RayIntersectionClique.toInt])
      (by norm_num [rep, toPoint, RayIntersectionClique.toInt]),
    mem_seg _ (1 / 2) _ (by norm_num) (by norm_num)
      (by norm_num [rep, toPoint, RayIntersectionClique.toInt])
      (by norm_num [rep, toPoint, RayIntersectionClique.toInt])⟩

/-- The segments of `0` and `2` lie on the lines `y = 0` and `y = 2`, so they are disjoint. -/
private theorem apart02 : ¬ (segPoints (rep 0) ∩ segPoints (rep 2)).Nonempty := by
  rintro ⟨p, h0, h2⟩
  have e0 := seg_y _ h0 (by norm_num [rep, toPoint, RayIntersectionClique.toInt])
  have e2 := seg_y _ h2 (by norm_num [rep, toPoint, RayIntersectionClique.toInt])
  rw [e0] at e2
  norm_num [rep, toPoint, RayIntersectionClique.toInt] at e2

private theorem p3_twoDir : TwoDirRecognition.IsTwoDir (Graph p3) := by
  refine ⟨rep, fun v => ?_, fun u v huv => ?_⟩
  · fin_cases v <;> norm_num [TwoDirRecognition.IsAxisSegment, rep, toPoint,
      RayIntersectionClique.toInt]
  · fin_cases u <;> fin_cases v
    all_goals first
      | exact absurd rfl huv
      | exact iff_of_true (by decide) meet01
      | exact iff_of_true (by decide) meet12
      | exact iff_of_true (by decide) (Set.inter_comm _ _ ▸ meet01)
      | exact iff_of_true (by decide) (Set.inter_comm _ _ ▸ meet12)
      | exact iff_of_false (by decide) apart02
      | exact iff_of_false (by decide) (Set.inter_comm (segPoints (rep 0)) _ ▸ apart02)

/-- The decision problem accepts the path with `K = 2`. -/
example : independentSetTwoDirDec (bitEncode p3) = true := by
  have hw : WellFormed p3 :=
    ⟨by unfold TwoDirRecognition.WellFormed; decide, p3_twoDir, by decide, by decide⟩
  have hf : TriangleFreeIndependentSetFeasible p3 := ⟨{0, 2}, by decide, indep_of _ _ (by decide)⟩
  simp [independentSetTwoDirDec, bitDecode_bitEncode, hw, hf]

/-- The path with `K = 3` is a well-formed 2-DIR instance, but every vertex would be needed and
`0 - 1` is an edge: rejected. -/
example : independentSetTwoDirDec (bitEncode p3Three) = false := by
  have hw : WellFormed p3Three :=
    ⟨by unfold TwoDirRecognition.WellFormed; decide, p3_twoDir, by decide, by decide⟩
  have hf := not_feasible_of_adj p3Three (by decide) 0 1 (by decide)
  simp [independentSetTwoDirDec, bitDecode_bitEncode, hw, hf]

/-- A self-loop is malformed. -/
example : ¬ WellFormed ((1, [(0, 0)], 1) : TriangleFreeIndependentSetInstance) :=
  fun h => absurd h.1 (by unfold TwoDirRecognition.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : independentSetTwoDirDec [true] = false := by
  have h : bitDecode (α := TriangleFreeIndependentSetInstance) [true] = none := rfl
  simp [independentSetTwoDirDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoDir
