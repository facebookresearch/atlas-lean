/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.OrthocentricTetrahedron
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

open scoped RealInnerProductSpace
open MathlibExt.Geometry.Euclidean

namespace MathlibExtTest.OrthocentricTetrahedron

private abbrev E := EuclideanSpace ℝ (Fin 3)

private noncomputable def e (i : Fin 3) : E := EuclideanSpace.basisFun (Fin 3) ℝ i

private noncomputable def points : Fin 4 → E := Fin.cons 0 e

private theorem independent : AffineIndependent ℝ points := by
  apply (affineIndependent_iff_linearIndependent_vsub ℝ points 0).2
  let f : {i : Fin 4 // i ≠ 0} → Fin 3 := fun i => (0 : Fin 3).predAbove i.val
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact (Fin.succ_predAbove_zero a.property).symm.trans
      ((congrArg Fin.succ h).trans (Fin.succ_predAbove_zero b.property))
  have he : LinearIndependent ℝ e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent
  convert he.comp f hf using 1
  ext i : 1
  change points i.val - points 0 = e (f i)
  simp only [points, Fin.cons_zero, sub_zero]
  have hi : (f i).succ = i.val := Fin.succ_predAbove_zero i.property
  rw [← hi, Fin.cons_succ]

private noncomputable def tetrahedron : Affine.Simplex ℝ E 3 := ⟨points, independent⟩

private theorem inner_e_of_ne {i j : Fin 3} (h : i ≠ j) : ⟪e i, e j⟫ = 0 := by
  rw [e, EuclideanSpace.basisFun_inner, e, EuclideanSpace.basisFun_apply]
  simp [h]

private theorem isOrthocentric : IsOrthocentricTetrahedron tetrahedron := by
  apply (isOrthocentricTetrahedron_iff_two_pairs tetrahedron).2
  change ⟪e 0 - 0, e 2 - e 1⟫ = 0 ∧ ⟪e 1 - 0, e 2 - e 0⟫ = 0
  simp only [sub_zero, inner_sub_right, inner_e_of_ne (by decide : (0 : Fin 3) ≠ 2),
    inner_e_of_ne (by decide : (0 : Fin 3) ≠ 1), inner_e_of_ne (by decide : (1 : Fin 3) ≠ 2),
    inner_e_of_ne (by decide : (1 : Fin 3) ≠ 0), sub_self, and_self]

/-- The origin and the three coordinate unit vectors form a concrete orthocentric tetrahedron.
Check the third pair in reversed order and the squared-length criterion. -/
example : ⟪tetrahedron.points 0 -ᵥ tetrahedron.points 3,
    tetrahedron.points 1 -ᵥ tetrahedron.points 2⟫ = 0 ∧
    (dist (tetrahedron.points 0) (tetrahedron.points 1) ^ 2 +
      dist (tetrahedron.points 2) (tetrahedron.points 3) ^ 2 =
      dist (tetrahedron.points 0) (tetrahedron.points 2) ^ 2 +
      dist (tetrahedron.points 1) (tetrahedron.points 3) ^ 2) := by
  refine ⟨isOrthocentric.inner_opposite_eq_zero (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), ?_⟩
  exact ((isOrthocentricTetrahedron_iff_sq_dist tetrahedron).1 isOrthocentric).1

/-- The concrete tetrahedron has a unique common point of its four altitudes, and the
reflection of its circumcenter in its centroid lies on the altitude from vertex `3`. -/
example : (∃! q : E, ∀ i : Fin 4, q ∈ tetrahedron.altitude i) ∧
    (2 : ℝ) • (tetrahedron.centroid -ᵥ tetrahedron.circumcenter) +ᵥ tetrahedron.circumcenter ∈
      tetrahedron.altitude 3 :=
  ⟨isOrthocentric.existsUnique_mem_all_altitudes,
    isOrthocentric.reflected_circumcenter_mem_altitude 3⟩

end MathlibExtTest.OrthocentricTetrahedron
