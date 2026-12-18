/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.PolygonTriangulation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MathlibExt.Geometry.PolygonTriangulation

open MathlibExt.Geometry.SegmentVisibilityShared Set

/-- The vertices `(0, 0), (1, 0), (1, 1), (0, 1)` of the unit square, in this order. -/
private def square : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 0), (1, 1), (0, 1)]

/-- The filled unit square. -/
private def squareRegion : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

private theorem edge_square_zero : edge square 0 = Icc 0 1 ×ˢ {0} := by
  have h : edge square 0 = segment ℝ ((0 : ℝ), (0 : ℝ)) (1, 0) := by
    rw [edge, show finRotate 4 0 = 1 by decide]; rfl
  rw [h, ← Prod.image_mk_segment_left, segment_eq_Icc zero_le_one, prod_singleton]

private theorem edge_square_one : edge square 1 = {1} ×ˢ Icc 0 1 := by
  have h : edge square 1 = segment ℝ ((1 : ℝ), (0 : ℝ)) (1, 1) := by
    rw [edge, show finRotate 4 1 = 2 by decide]; rfl
  rw [h, ← Prod.image_mk_segment_right, segment_eq_Icc zero_le_one, singleton_prod]

private theorem edge_square_two : edge square 2 = Icc 0 1 ×ˢ {1} := by
  have h : edge square 2 = segment ℝ ((1 : ℝ), (1 : ℝ)) (0, 1) := by
    rw [edge, show finRotate 4 2 = 3 by decide]; rfl
  rw [h, ← Prod.image_mk_segment_left, segment_symm, segment_eq_Icc zero_le_one, prod_singleton]

private theorem edge_square_three : edge square 3 = {0} ×ˢ Icc 0 1 := by
  have h : edge square 3 = segment ℝ ((0 : ℝ), (1 : ℝ)) (0, 0) := by
    rw [edge, show finRotate 4 3 = 0 by decide]; rfl
  rw [h, ← Prod.image_mk_segment_right, segment_symm, segment_eq_Icc zero_le_one, singleton_prod]

private theorem interior_squareRegion : interior squareRegion = Ioo 0 1 ×ˢ Ioo 0 1 := by
  rw [squareRegion, interior_prod_eq, interior_Icc]

private theorem fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

private theorem isSimplePolygon_square : IsSimplePolygon square := by
  have r0 : finRotate 4 0 = 1 := by decide
  have r1 : finRotate 4 1 = 2 := by decide
  have r2 : finRotate 4 2 = 3 := by decide
  have r3 : finRotate 4 3 = 0 := by decide
  refine ⟨by norm_num, fun i => ?_, fun i j hij => ?_⟩
  · rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [r0, r1, r2, r3, square]
  · rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp only [ne_eq, not_true_eq_false] at hij <;>
      refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩ <;>
      first
        | exact absurd h (by decide)
        | exact absurd h' (by decide)
        | (simp only [edge_square_zero, edge_square_one, edge_square_two, edge_square_three]
           first
             | exact disjoint_prod.mpr (Or.inl (disjoint_singleton.mpr (by norm_num)))
             | exact disjoint_prod.mpr (Or.inr (disjoint_singleton.mpr (by norm_num)))
             | (ext ⟨x, y⟩
                simp only [square, mem_inter_iff, mem_prod, mem_Icc, mem_singleton_iff,
                  Prod.mk.injEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                constructor
                · intro hp
                  simp only [hp, and_self]
                · rintro ⟨rfl, rfl⟩
                  norm_num))

private theorem frontier_squareRegion : frontier squareRegion = ⋃ i, edge square i := by
  rw [squareRegion, frontier_prod_eq, closure_Icc, frontier_Icc zero_le_one]
  apply Subset.antisymm
  · rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · rcases hy with rfl | rfl
      · exact mem_iUnion.mpr ⟨0, by rw [edge_square_zero]; exact ⟨hx, rfl⟩⟩
      · exact mem_iUnion.mpr ⟨2, by rw [edge_square_two]; exact ⟨hx, rfl⟩⟩
    · rcases hx with rfl | rfl
      · exact mem_iUnion.mpr ⟨3, by rw [edge_square_three]; exact ⟨rfl, hy⟩⟩
      · exact mem_iUnion.mpr ⟨1, by rw [edge_square_one]; exact ⟨rfl, hy⟩⟩
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · rw [edge_square_zero] at hi
      exact Or.inl ⟨hi.1, Or.inl hi.2⟩
    · rw [edge_square_one] at hi
      exact Or.inr ⟨Or.inr hi.1, hi.2⟩
    · rw [edge_square_two] at hi
      exact Or.inl ⟨hi.1, Or.inr hi.2⟩
    · rw [edge_square_three] at hi
      exact Or.inr ⟨Or.inl hi.1, hi.2⟩

/-- The unit square is a polygon region. -/
private theorem isPolygonRegion_square : IsPolygonRegion square squareRegion :=
  ⟨isSimplePolygon_square, isCompact_Icc.prod isCompact_Icc,
    ⟨(1 / 2, 1 / 2), by rw [interior_squareRegion]; constructor <;> constructor <;> norm_num⟩,
    frontier_squareRegion⟩

/-- The segment from `(0, 0)` to `(1, 1)` is a diagonal of the unit square. -/
private theorem isDiagonal_zero_two :
    (diagonalAndTriangulationDefinitions square squareRegion isPolygonRegion_square).IsDiagonal
      (0, 2) := by
  rw [DiagonalAndTriangulationDefinitions.diagonal_iff]
  refine ⟨by decide, by simp [square], ?_⟩
  rw [interior_squareRegion]
  rintro p ⟨a, b, ha, hb, hab, rfl⟩
  simp only [square, mem_prod, mem_Ioo]
  norm_num
  exact ⟨hb, by linarith⟩

example : (diagonalAndTriangulationDefinitions square squareRegion
    isPolygonRegion_square).IsDiagonal (0, 2) :=
  isDiagonal_zero_two

/-- An edge of the square is no diagonal: its open segment lies on the boundary. -/
example : ¬ (diagonalAndTriangulationDefinitions square squareRegion
    isPolygonRegion_square).IsDiagonal (0, 1) := by
  rw [DiagonalAndTriangulationDefinitions.diagonal_iff]
  rintro ⟨-, -, h⟩
  have hm : ((1 : ℝ) / 2, (0 : ℝ)) ∈ openSegment ℝ (square 0) (square 1) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [square]⟩
  have hi := h hm
  rw [interior_squareRegion] at hi
  exact lt_irrefl _ hi.2.1

/-- Each diagonal is represented once, with its smaller vertex index first. -/
example : ¬ (diagonalAndTriangulationDefinitions square squareRegion
    isPolygonRegion_square).IsDiagonal (2, 0) := by
  rw [DiagonalAndTriangulationDefinitions.diagonal_iff]
  rintro ⟨h, -⟩
  exact absurd h (by decide)

/-- The diagonal set of a triangulation is maximal: the empty set is not, since the diagonal from
`(0, 0)` to `(1, 1)` can be added to it. -/
example (T : Set (Affine.Triangle ℝ (ℝ × ℝ))) : ¬ (diagonalAndTriangulationDefinitions square
    squareRegion isPolygonRegion_square).IsTriangulation ∅ T := by
  rw [DiagonalAndTriangulationDefinitions.triangulation_iff]
  rintro ⟨hmax, -⟩
  have hle := hmax.2 (y := {(0, 2)})
    ⟨fun d hd => (mem_singleton_iff.mp hd) ▸ isDiagonal_zero_two, pairwise_singleton _ _⟩
    (empty_subset _)
  exact hle (mem_singleton _)

/-- The two diagonals of the square cross at its centre, so no triangulation uses both. -/
example (T : Set (Affine.Triangle ℝ (ℝ × ℝ))) : ¬ (diagonalAndTriangulationDefinitions square
    squareRegion isPolygonRegion_square).IsTriangulation {(0, 2), (1, 3)} T := by
  rw [DiagonalAndTriangulationDefinitions.triangulation_iff]
  rintro ⟨⟨⟨-, hpair⟩, -⟩, -⟩
  have hc := hpair (mem_insert _ _) (mem_insert_of_mem _ (mem_singleton _)) (by decide)
  have hm : ((1 : ℝ) / 2, (1 : ℝ) / 2) ∈ chord square (0, 2) ∩ chord square (1, 3) :=
    ⟨⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [square]⟩,
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [square]⟩⟩
  have hv := hc hm
  simp [square] at hv

/-- The closed triangles of a triangulation cover the region, so the empty family is none. -/
example (D : Set (Fin 4 × Fin 4)) : ¬ (diagonalAndTriangulationDefinitions square squareRegion
    isPolygonRegion_square).IsTriangulation D ∅ := by
  rw [DiagonalAndTriangulationDefinitions.triangulation_iff]
  rintro ⟨-, -, -, hcover, -⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ squareRegion := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  rw [← hcover] at h0
  simp at h0

end MathlibExt.Geometry.PolygonTriangulation
