/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.SegmentVisibilityShared

namespace MathlibExt.Geometry.SegmentVisibilityShared

/-- A single segment from `(0, 0)` to `(1, 0)`. -/
private noncomputable def unitSeg : Fin (2 * 1) → ℝ × ℝ := ![(0, 0), (1, 0)]

/-- Both endpoints lie on their segment. -/
example : unitSeg 0 ∈ seg unitSeg 0 ∧ unitSeg 1 ∈ seg unitSeg 0 :=
  ⟨left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩

/-- The two endpoints of one segment are adjacent in the segment visibility graph. -/
example : SegAdj unitSeg 0 1 := ⟨by decide, Or.inl rfl⟩

/-- No endpoint is adjacent to itself. -/
example (e : Fin (2 * 1) → ℝ × ℝ) (i : Fin (2 * 1)) : ¬ SegAdj e i i := fun h => h.1 rfl

/-- A single nondegenerate segment is a disjoint segment family. -/
example : IsDisjointSegmentFamily unitSeg := by
  refine ⟨fun k => ?_, fun k l hkl => absurd (Subsingleton.elim k l) hkl⟩
  have hk : k = 0 := Subsingleton.elim k 0
  subst hk
  simp [unitSeg]

/-- A segment with equal endpoints is degenerate, so no disjoint segment family. -/
example : ¬ IsDisjointSegmentFamily (m := 1) ![((0 : ℝ), (0 : ℝ)), (0, 0)] := fun h =>
  h.1 0 rfl

/-- The empty set has empty interior, so it is the region of no polygon. -/
example {n : ℕ} (v : Fin n → ℝ × ℝ) : ¬ IsRegion v ∅ := fun h => by
  obtain ⟨x, hx⟩ := h.2.1
  simp at hx

end MathlibExt.Geometry.SegmentVisibilityShared
