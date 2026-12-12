/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Weitzenbock
import Mathlib.Tactic.NormNum

/-!
# Tests for Weitzenböck's inequality

The 3–4–5 right triangle exercises strict inequality, and an equilateral triangle of side
length two exercises equality. Both triangles are affinely independent.

## References

* D. Ş. Marinescu, M. Monea, M. Opincariu and M. Stroe,
  *Note on Hadwiger–Finsler's inequalities*, Journal of Mathematical Inequalities 6 (2012),
  no. 1, 57–64, §2.1 and inequality (1), https://files.ele-math.com/articles/jmi-06-05.pdf.
* Wikipedia, *Weitzenböck's inequality*, revision 1363842456.
* Wikipedia, *Hadwiger–Finsler inequality*, revision 1373522519, related inequalities.
-/

namespace MathlibExtTest.Geometry.Weitzenbock

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private def triangle (u x y : ℝ) (hu : u ≠ 0) (hy : y ≠ 0) : Affine.Triangle ℝ Plane := by
  let A := point 0 0
  let B := point u 0
  let C := point x y
  have hAB : A ≠ B := by
    intro h
    have h0 := congrArg (fun p : Plane ↦ p 0) h
    exact hu (by simpa [A, B, point] using h0.symm)
  have hC : C ∉ affineSpan ℝ ({A, B} : Set Plane) := by
    intro h
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
    have h1 := congrArg (fun p : Plane ↦ p 1) hr
    exact hy (by simpa [A, B, C, point, AffineMap.lineMap_apply_module] using h1.symm)
  exact ⟨![A, B, C], affineIndependent_of_ne_of_mem_of_mem_of_notMem hAB
    (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp)) hC⟩

private def rightTriangle := triangle 3 0 4 (by norm_num) (by norm_num)

example : 4 * Real.sqrt 3 * rightTriangle.volume < 50 := by
  have hsides : dist (rightTriangle.points 1) (rightTriangle.points 2) = 5 ∧
      dist (rightTriangle.points 2) (rightTriangle.points 0) = 4 ∧
      dist (rightTriangle.points 0) (rightTriangle.points 1) = 3 := by
    norm_num [rightTriangle, triangle, point, EuclideanSpace.dist_eq, Fin.sum_univ_two,
      Real.dist_eq, Real.sqrt_eq_iff_eq_sq]
  obtain ⟨ha, hb, hc⟩ := hsides
  have h : 4 * Real.sqrt 3 * rightTriangle.volume ≤ 50 ∧
      (4 * Real.sqrt 3 * rightTriangle.volume = 50 ↔ False) := by
    convert MetaMathlibExt.weitzenbock_inequality rightTriangle using 1 <;>
      norm_num [ha, hb, hc]
  exact lt_of_le_of_ne h.1 (fun heq ↦ h.2.mp heq)

private noncomputable def equilateralTriangle :=
  triangle 2 1 (Real.sqrt 3) (by norm_num) (Real.sqrt_pos.2 (by norm_num)).ne'

example : 4 * Real.sqrt 3 * equilateralTriangle.volume = 12 := by
  have hsides : dist (equilateralTriangle.points 1) (equilateralTriangle.points 2) = 2 ∧
      dist (equilateralTriangle.points 2) (equilateralTriangle.points 0) = 2 ∧
      dist (equilateralTriangle.points 0) (equilateralTriangle.points 1) = 2 := by
    norm_num [equilateralTriangle, triangle, point, EuclideanSpace.dist_eq, Fin.sum_univ_two,
      Real.dist_eq, Real.sq_sqrt, Real.sqrt_eq_iff_eq_sq]
  obtain ⟨ha, hb, hc⟩ := hsides
  convert (MetaMathlibExt.weitzenbock_inequality equilateralTriangle).2.mpr
    ⟨ha.trans hb.symm, hb.trans hc.symm⟩ using 1; norm_num [ha, hb, hc]

end MathlibExtTest.Geometry.Weitzenbock
