/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.GallaiTriangleLineArrangement
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

open MathlibExt.Geometry.GallaiTriangleLineArrangementErdosProblem209Wanted

-- The negated existential supplies an actual bad arrangement at *each* requested size.
private theorem bad_of_size {d : ℕ} (hd : 4 ≤ d) :
    ∃ A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))), A.card = d ∧
      (∀ L ∈ A, IsLine L) ∧ (∀ L ∈ A, ∀ M ∈ A, L ≠ M → ¬ L.Parallel M) ∧
      (∀ p, lineMultiplicity A p ≤ 3) ∧ ¬ HasGallaiTriangle A := by
  classical
  by_contra! h
  apply lineArrangementHasGallaiTriangle_refuted
  exact ⟨d, hd, h⟩

-- The smallest admissible size and the first size that needs the twisted coset.
example : ∃ A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
    A.card = 4 ∧ ¬ HasGallaiTriangle A := by
  obtain ⟨A, h, -, -, -, hbad⟩ := bad_of_size (d := 4) (by decide)
  exact ⟨A, h, hbad⟩

example : ∃ A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))), A.card = 9 ∧
    (∀ p, lineMultiplicity A p ≤ 3) ∧ ¬ HasGallaiTriangle A := by
  obtain ⟨A, h, -, -, hm, hbad⟩ := bad_of_size (d := 9) (by decide)
  exact ⟨A, h, hm, hbad⟩

-- In contrast, the three side lines of a nondegenerate triangle do form a Gallai triangle:
-- each vertex lies on the two sides other than the side opposite it.
open Classical in
example (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    HasGallaiTriangle (Finset.univ.image fun i : Fin 3 ↦
      affineSpan ℝ (Set.range (T.faceOpposite i).points)) := by
  classical
  let L (i : Fin 3) := affineSpan ℝ (Set.range (T.faceOpposite i).points)
  let A := Finset.univ.image L
  have hmem (i : Fin 3) : L i ∈ A := Finset.mem_image_of_mem L (Finset.mem_univ i)
  have inc (j i : Fin 3) : T.points j ∈ L i ↔ j ≠ i := T.points_mem_affineSpan_faceOpposite
  have inj : Function.Injective L := by
    intro i j e
    by_contra ne
    have h := (inc i j).mpr ne
    rw [← e] at h
    exact (inc i i).mp h rfl
  have ordinary (j : Fin 3) : lineMultiplicity A (T.points j) = 2 := by
    change (Finset.filter _ (Finset.univ.image L)).card = 2
    rw [Finset.filter_image, Finset.card_image_of_injective _ inj]
    simp only [inc]
    fin_cases j <;> decide
  refine ⟨L 0, hmem 0, L 1, hmem 1, L 2, hmem 2, inj.ne (by decide), inj.ne (by decide),
    inj.ne (by decide), T.points 0, T.points 1, T.points 2, T.independent.injective.ne (by decide),
    T.independent.injective.ne (by decide), T.independent.injective.ne (by decide), ?_, ?_, ?_, ?_,
    ?_, ?_, ordinary 0, ordinary 1, ordinary 2⟩ <;> exact (inc _ _).mpr (by decide)
