/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.CornerPoints

@[expose] public section

open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.CornerPoints

open EuclideanQuadrant

/-- The origin of the quadrant in dimension `2`. -/
private theorem origin_isCorner : (0 : EuclideanQuadrant 2).IsCorner :=
  ⟨0, 1, by decide, rfl, rfl⟩

/-- The origin of the quadrant model in dimension `2` is a corner point. -/
example : IsCornerPoint 2 (0 : EuclideanQuadrant 2) :=
  isCornerPoint_iff_isCorner_chartAt.mpr origin_isCorner

/-- Every chart of the maximal atlas of the quadrant itself sends the origin to a corner. -/
example {e : OpenPartialHomeomorph (EuclideanQuadrant 2) (EuclideanQuadrant 2)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡c 2) ∞ (EuclideanQuadrant 2))
    (h0 : (0 : EuclideanQuadrant 2) ∈ e.source) : (e 0).IsCorner :=
  (isCornerPoint_iff_of_mem_maximalAtlas (by simp) he h0).mp
    (isCornerPoint_iff_isCorner_chartAt.mpr origin_isCorner)

/-- The point `(0, 1)` of the quadrant. -/
private def p01 : EuclideanQuadrant 2 :=
  ⟨WithLp.toLp 2 ![0, 1], fun i ↦ by fin_cases i <;> simp⟩

/-- `(0, 1)` is a boundary point of the quadrant but not a corner point. -/
example : (𝓡c 2).IsBoundaryPoint p01 ∧ ¬ IsCornerPoint 2 p01 := by
  refine ⟨?_, ?_⟩
  · rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_eq_iUnion]
    exact Set.mem_iUnion.mpr ⟨0, Set.mem_range_self _, rfl⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    have h1 : ((chartAt (EuclideanQuadrant 2) p01 p01).1 1) = 1 := rfl
    fin_cases i <;> fin_cases j <;> simp_all [p01]

/-- The point `(2, 5)` of the quadrant goes to `(2, 3)` in the half-space. -/
private theorem image_two_five :
    homeomorphHalfSpace 2 ⟨WithLp.toLp 2 ![2, 5], fun i ↦ by fin_cases i <;> norm_num⟩ =
      ⟨WithLp.toLp 2 ![2, 3], by norm_num⟩ := by
  ext i
  rw [coe_homeomorphHalfSpace_apply]
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
  · rw [toHalfSpaceFun_apply_zero]
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.le_inf' _ _ fun j _ ↦ ?_)
    fin_cases j <;> norm_num
  · rw [toHalfSpaceFun_apply_of_ne_zero _ (by decide)]
    norm_num

/-- The point `(5, 2)`, whose smallest coordinate is not the first one, goes to `(2, -3)`. -/
private theorem image_five_two :
    homeomorphHalfSpace 2 ⟨WithLp.toLp 2 ![5, 2], fun i ↦ by fin_cases i <;> norm_num⟩ =
      ⟨WithLp.toLp 2 ![2, -3], by norm_num⟩ := by
  ext i
  rw [coe_homeomorphHalfSpace_apply]
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
  · rw [toHalfSpaceFun_apply_zero]
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 1)) (Finset.le_inf' _ _ fun j _ ↦ ?_)
    fin_cases j <;> norm_num
  · rw [toHalfSpaceFun_apply_of_ne_zero _ (by decide)]
    norm_num

/-- The inverse homeomorphism sends `(2, 3)` back to `(2, 5)`. -/
example : ((homeomorphHalfSpace 2).symm ⟨WithLp.toLp 2 ![2, 3], by norm_num⟩).1 =
    WithLp.toLp 2 ![2, 5] := by
  rw [(homeomorphHalfSpace 2).symm_apply_eq.mpr image_two_five.symm]

/-- The inverse homeomorphism sends `(2, -3)` back to `(5, 2)`, computed directly with
`ofHalfSpaceFun`: here `z = (0, -3)`, `μ = -3` and the image is `(2 + 3 + 0, 2 + 3 - 3)`. -/
example : ((homeomorphHalfSpace 2).symm ⟨WithLp.toLp 2 ![2, -3], by norm_num⟩).1 =
    WithLp.toLp 2 ![5, 2] := by
  rw [coe_homeomorphHalfSpace_symm_apply]
  have hμ : Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩
      (fun j : Fin 2 ↦ if j = 0 then (0 : ℝ) else (WithLp.toLp 2 ![(2 : ℝ), -3]) j) = -3 := by
    refine le_antisymm (Finset.inf'_le_of_le _ (Finset.mem_univ 1) (by simp))
      (Finset.le_inf' _ _ fun j _ ↦ ?_)
    fin_cases j <;> norm_num
  ext i
  simp only [ofHalfSpaceFun, PiLp.toLp_apply, hμ]
  fin_cases i <;> norm_num

/-- In dimension `1` the quadrant and the half-space are the same set, and the homeomorphism is
the identity. -/
example (x : EuclideanQuadrant 1) : (homeomorphHalfSpace 1 x).1 = x.1 := by
  rw [coe_homeomorphHalfSpace_apply]
  ext i
  fin_cases i
  dsimp only [Fin.zero_eta]
  rw [toHalfSpaceFun_apply_zero]
  exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
    (Finset.le_inf' _ _ fun j _ ↦ by fin_cases j; rfl)

/-- Corner points are boundary points. -/
example {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]
    {x : M} (h : IsCornerPoint n x) : (𝓡c n).IsBoundaryPoint x :=
  h.isBoundaryPoint

end MathlibExtTest.Geometry.Manifold.CornerPoints
