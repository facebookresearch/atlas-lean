/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.IntervalWedgeProduct

/-! # Product-square, sequence, and graph tests for the interval wedges -/

open Topology IntervalWedge Set Filter
open scoped unitInterval
noncomputable section
namespace MathlibExtTest.IntervalWedgeProduct

private def fourth : I := ⟨1 / 4, by norm_num, by norm_num⟩
private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

-- On the square with left label the identity sequence and right label 2, the unique
-- marked point is (1/4,1/4). A point with just one correct coordinate is not marked.
example : (arm (fun n : ℕ ↦ n) fourth, arm 2 fourth) ∈ marks ∧
    (arm (fun n : ℕ ↦ n) fourth, arm 2 half) ∉ marks := by
  let i := fun n : ℕ ↦ n
  have h : markTime (i 2) = fourth := Subtype.ext (by rw [markTime_val]; norm_num [fourth, i])
  have eq := square_preimage_marks i 2
  change (fourth, fourth) ∈ Prod.map (arm i) (arm 2) ⁻¹' marks ∧
    (fourth, half) ∉ Prod.map (arm i) (arm 2) ⁻¹' marks
  rw [eq, h]; simp [half, fourth]

-- No sequence of marks detects this point of the closure. Its range together with its
-- limit would be compact, so it would lie in a finite closed set avoiding the vertex pair.
example (u : ℕ → ProductSpace) (hu : ∀ n, u n ∈ marks) :
    ¬ Tendsto u atTop (𝓝 (vertex, vertex)) := by
  intro h
  let K := insert (vertex, vertex) (range u)
  have hf := finite_inter_marks h.isCompact_insert_range
  have e : (vertex, vertex) ∈ marks ∩ K := hf.isClosed.mem_of_tendsto h
    (Eventually.of_forall fun n ↦ ⟨hu n, mem_insert_of_mem _ (mem_range_self n)⟩)
  exact vertex_mem_closure_sdiff.2 e.1

-- Compact probes other than sequences can run in either graph; their image still uses
-- only finitely many arms. In particular an interval path cannot visit infinitely many.
example {ι : Type*} (p : C(I, IntervalWedge ι)) :
    {i : ι | ∃ t : Ioc (0 : ℝ) 1, ∃ u : I, p u = point i t}.Finite :=
  finite_support (isCompact_range p.continuous)

-- The graph structure retains the actual closed interval of each edge, with a shared
-- initial endpoint even when the indices are different.
example (i j : ℕ) (h : i ≠ j) :
    letI := graphCW ℕ
    RelCWComplex.closedCell (C := (univ : Set (IntervalWedge ℕ))) 1 (edgeLabels ℕ i) ∩
      RelCWComplex.closedCell (C := (univ : Set (IntervalWedge ℕ))) 1 (edgeLabels ℕ j) =
        {vertex} := by
  let := graphCW ℕ
  rw [closedCell_edge, closedCell_edge]; ext w; constructor
  · rintro ⟨⟨t, rfl⟩, s, e⟩
    have ht := (arm_eq_arm_iff.mp e.symm).2.resolve_right h
    rw [ht, arm_zero]; rfl
  · rintro rfl; exact ⟨⟨0, arm_zero i⟩, ⟨0, arm_zero j⟩⟩

end MathlibExtTest.IntervalWedgeProduct
