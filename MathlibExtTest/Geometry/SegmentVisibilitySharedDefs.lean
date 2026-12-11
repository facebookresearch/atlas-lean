/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.SegmentVisibilitySharedDefs
import Mathlib.Tactic.Linarith

namespace MathlibExt.Geometry.SegmentVisibilityShared

/-- A polygon whose three vertices are `(0, 0), (1, 0), (0, 1)`, in this order, is simple. -/
private theorem isSimplePolygon_rightTriangle (v : Fin 3 → ℝ × ℝ) (h0 : v 0 = (0, 0))
    (h1 : v 1 = (1, 0)) (h2 : v 2 = (0, 1)) : IsSimplePolygon v := by
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  have hcons : ∀ i, edge v i ∩ edge v (finRotate 3 i) = {v (finRotate 3 i)} := by
    intro i
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
      simp only [edge, r0, r1, r2, h0, h1, h2] <;>
      ext p <;>
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff] <;>
      constructor <;>
      first
        | (rintro rfl; exact ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩)
        | (rintro ⟨⟨a, b, -, -, hab, rfl⟩, ⟨c, d, -, -, hcd, h⟩⟩
           have hx := congrArg Prod.fst h
           have hy := congrArg Prod.snd h
           simp at hx hy
           ext <;> simp <;> linarith)
  refine ⟨le_rfl, fun i => ?_, fun i j hij => ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩⟩
  · rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
      simp [r0, r1, r2, h0, h1, h2]
  · subst h
    exact hcons i
  · subst h
    rw [Set.inter_comm]
    exact hcons j
  · exact absurd ((by decide : ∀ i j : Fin 3, i ≠ j → j ≠ finRotate 3 i → i = finRotate 3 j)
      i j hij h) h'

/-- The right triangle `(0, 0), (1, 0), (0, 1)` is a simple polygon. -/
example : IsSimplePolygon ![((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)] :=
  isSimplePolygon_rightTriangle _ rfl rfl rfl

/-- Two vertices do not make a simple polygon. -/
example (v : Fin 2 → ℝ × ℝ) : ¬ IsSimplePolygon v := fun h => by
  have := h.1
  omega

/-- A repeated consecutive vertex gives a degenerate edge, so no simple polygon. -/
example : ¬ IsSimplePolygon ![((0 : ℝ), (0 : ℝ)), (0, 0), (1, 0)] := fun h =>
  h.2.1 0 rfl

end MathlibExt.Geometry.SegmentVisibilityShared
