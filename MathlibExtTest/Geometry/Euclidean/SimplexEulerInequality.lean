/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.SimplexEulerInequality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped RealInnerProductSpace
open EuclideanGeometry InnerProductSpace

namespace MathlibExtTest.SimplexEulerInequality

private noncomputable def segment : Affine.Simplex ℝ ℝ 1 :=
  ⟨![0, 6], affineIndependent_of_ne ℝ (by norm_num : (0 : ℝ) ≠ 6)⟩

/-- For a segment of length six, evaluate both radii and check the dimension-one bound. -/
example : segment.circumradius = 3 ∧ segment.inradius = 3 ∧
    (1 : ℝ) * segment.inradius ≤ segment.circumradius := by
  have h0 : (0 : ℝ) ∈ affineSpan ℝ (Set.range segment.points) :=
    mem_affineSpan _ ⟨0, rfl⟩
  have h6 : (6 : ℝ) ∈ affineSpan ℝ (Set.range segment.points) :=
    mem_affineSpan _ ⟨1, rfl⟩
  have h3 : (3 : ℝ) ∈ affineSpan ℝ (Set.range segment.points) := by
    have h := AffineMap.lineMap_mem (1 / 2 : ℝ) h0 h6
    norm_num [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul] at h
    exact h
  refine ⟨(segment.eq_circumradius_of_dist_eq h3 fun i ↦ ?_).symm, ?_, ?_⟩
  · fin_cases i <;> norm_num [segment, Real.dist_eq]
  · rw [segment.inradius_eq_abs_inv_sum]
    norm_num [Affine.Simplex.excenterWeightsUnnorm_empty_apply, Affine.Simplex.height_eq_dist,
      Fin.sum_univ_two, segment, Real.dist_eq]
  · simpa only [Nat.cast_one] using segment.mul_inradius_le_circumradius

private abbrev E := EuclideanSpace ℝ (Fin 4)

private noncomputable def e (i : Fin 4) : E := EuclideanSpace.basisFun (Fin 4) ℝ i

private noncomputable def tetrahedron : Affine.Simplex ℝ E 3 :=
  ⟨e, (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.linearIndependent.affineIndependent⟩

private theorem inner_e (i j : Fin 4) : ⟪e i, e j⟫ = if i = j then 1 else 0 := by
  rw [e, EuclideanSpace.basisFun_inner, e, EuclideanSpace.basisFun_apply]
  by_cases h : i = j <;> simp [h]

private theorem dist_e_sq {i j : Fin 4} (h : i ≠ j) : dist (e i) (e j) ^ 2 = 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right]
  have hnorm (k : Fin 4) : ‖e k‖ = 1 := (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one k
  norm_num [inner_e, h, h.symm, hnorm]

private theorem regular : tetrahedron.Equilateral := by
  refine ⟨Real.sqrt 2, fun i j h ↦ ?_⟩
  change dist (e i) (e j) = Real.sqrt 2
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [dist_e_sq h, Real.sq_sqrt (by norm_num)]

/-- The four coordinate unit vectors form a regular tetrahedron in ambient dimension four.
Its circumradius is exactly three times its positive inradius. -/
example : tetrahedron.circumradius = (3 : ℝ) * tetrahedron.inradius ∧
    tetrahedron.inradius < tetrahedron.circumradius := by
  have he := tetrahedron.circumradius_eq_mul_inradius_of_equilateral regular
  refine ⟨he, ?_⟩
  change tetrahedron.circumradius = (3 : ℝ) * tetrahedron.inradius at he
  rw [he]
  nlinarith [tetrahedron.inradius_pos]

end MathlibExtTest.SimplexEulerInequality
