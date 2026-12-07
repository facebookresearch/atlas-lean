/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.Lebesgue.SolidAngleWedge

/-!
# Tests for solid angles of wedges
-/

open MathlibExt

local notation "e₀" => (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))
local notation "e₁" => (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))

-- The wedge spanned by `u` and `v` is the set of nonnegative combinations of `u` and `v`.
example (w : EuclideanSpace ℝ (Fin 2)) :
    w ∈ PointedCone.hull ℝ {e₀, e₁} ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a • e₀ + b • e₁ :=
  mem_hull_pair_iff

-- The closed quadrant `{x ≥ 0, y ≥ 0}` of the Euclidean plane is the wedge spanned by the two
-- standard basis vectors, which are orthogonal; it subtends a quarter of the full angle.
example :
    solidAngle ((PointedCone.hull ℝ {e₀, e₁} : PointedCone ℝ (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) = 1 / 4 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  have horth : InnerProductGeometry.angle e₀ e₁ = Real.pi / 2 := by
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [EuclideanSpace.inner_single_left]
  rw [solidAngle_hull_pair (by simp) (by simp) (by rw [horth]; positivity)
    (by rw [horth]; linarith [Real.pi_pos]), horth]
  field_simp
  ring

-- The wedge between the first axis and the diagonal subtends an eighth of the full angle.
example :
    solidAngle ((PointedCone.hull ℝ {e₀, e₀ + e₁} :
      PointedCone ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) = 1 / 8 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hn : ‖e₀ + e₁‖ = √2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  have hangle : InnerProductGeometry.angle e₀ (e₀ + e₁) = Real.pi / 4 := by
    rw [InnerProductGeometry.angle, hn]
    have h1 : inner ℝ e₀ (e₀ + e₁) = 1 := by
      simp [inner_add_right, EuclideanSpace.inner_single_left]
    have h2 : (1 : ℝ) / (1 * √2) = Real.cos (Real.pi / 4) := by
      rw [Real.cos_pi_div_four, one_mul]
      field_simp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h1, show ‖e₀‖ = 1 by simp, h2,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hne : e₀ + e₁ ≠ 0 := fun h => by
    rw [h, norm_zero] at hn
    exact absurd hn.symm (by positivity)
  rw [solidAngle_hull_pair (by simp) hne (by rw [hangle]; positivity)
    (by rw [hangle]; linarith [Real.pi_pos]), hangle]
  field_simp
  ring

-- A dihedral wedge in a space of any dimension subtends the angle of its planar cross-section.
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K : Submodule ℝ E) (hK : Module.finrank ℝ Kᗮ = 2)
    {u v : Kᗮ} (hu : u ≠ 0) (hv : v ≠ 0) (h0 : 0 < InnerProductGeometry.angle u v)
    (hπ : InnerProductGeometry.angle u v < Real.pi) :
    solidAngle (Kᗮ.orthogonalProjectionOnto ⁻¹'
        ((PointedCone.hull ℝ {u, v} : PointedCone ℝ Kᗮ) : Set Kᗮ)) =
      solidAngle ((PointedCone.hull ℝ {u, v} : PointedCone ℝ Kᗮ) : Set Kᗮ) := by
  have : Fact (Module.finrank ℝ Kᗮ = 2) := ⟨hK⟩
  rw [solidAngle_preimage_hull_pair K hK hu hv h0 hπ, solidAngle_hull_pair hu hv h0 hπ]
