/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Convex.GeneralizedProjection
import Mathlib.Algebra.Order.Star.Real

open scoped InnerProductSpace
open scoped Matrix

/-!
# Generalized projection tests

Concrete checks of the generalized-projection API in one dimension:
quadratic-form evaluation, an explicit generalized projection with the
non-expansiveness inequality and existence, totalized projection checks with
its three zero fallback cases, measurability examples, and the two matrix
lemmas.
-/

namespace MathlibExt.Analysis.Convex.GeneralizedProjectionTest

open MathlibExt.Analysis.Convex.GeneralizedProjection

/-- Point of the one-dimensional Euclidean space with coordinate `r`. -/
noncomputable def pt (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![r]

private theorem inner_eq_dot (x y : EuclideanSpace ℝ (Fin 1)) :
    ⟪x, y⟫_ℝ = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

private theorem norm_sq_fin1 (w : EuclideanSpace ℝ (Fin 1)) :
    ‖w‖ ^ 2 = ((WithLp.ofLp w) 0) ^ 2 := by
  have h1 : (⟪w, w⟫_ℝ) = ‖w‖ ^ 2 := by exact_mod_cast inner_self_eq_norm_sq_to_K w
  have h2 : (⟪w, w⟫_ℝ) = ((WithLp.ofLp w) 0) ^ 2 := by
    rw [inner_eq_dot]
    simp only [dotProduct, Fin.sum_univ_one]
    ring
  rw [← h1, h2]

private theorem coord_mem_ball (c : ℝ) (z : EuclideanSpace ℝ (Fin 1))
    (hz : z ∈ Metric.closedBall (pt c) 1) :
    c - 1 ≤ (WithLp.ofLp z) 0 ∧ (WithLp.ofLp z) 0 ≤ c + 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hsq : ‖z - pt c‖ ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [norm_sq_fin1] at hsq
  have hcoord : (WithLp.ofLp (z - pt c)) 0 = (WithLp.ofLp z) 0 - c := by
    simp only [WithLp.ofLp_sub, Pi.sub_apply, pt, Matrix.cons_val_zero]
  rw [hcoord] at hsq
  have habs : |(WithLp.ofLp z) 0 - c| ≤ 1 := by
    have h := abs_le_of_sq_le_sq hsq (by norm_num)
    simpa using h
  rw [abs_le] at habs
  constructor <;> linarith [habs.1, habs.2]

private theorem dist_pt (r s : ℝ) : dist (pt r) (pt s) = |r - s| := by
  have hsq : dist (pt r) (pt s) ^ 2 = (r - s) ^ 2 := by
    rw [dist_eq_norm, norm_sq_fin1]
    congr 1
  have hnn : 0 ≤ dist (pt r) (pt s) := dist_nonneg
  calc dist (pt r) (pt s) = Real.sqrt (dist (pt r) (pt s) ^ 2) :=
        (Real.sqrt_sq hnn).symm
    _ = Real.sqrt ((r - s) ^ 2) := by rw [hsq]
    _ = |r - s| := Real.sqrt_sq_eq_abs _

private theorem coord_pt_sub (r s : ℝ) :
    (WithLp.ofLp (pt r - pt s)) 0 = r - s := rfl

private theorem coord_sub_pt (z : EuclideanSpace ℝ (Fin 1)) (s : ℝ) :
    (WithLp.ofLp (z - pt s)) 0 = (WithLp.ofLp z) 0 - s := rfl

private theorem toQuadraticForm'_apply (A : Matrix (Fin 1) (Fin 1) ℝ)
    (w : Fin 1 → ℝ) :
    Matrix.toQuadraticForm' A w = w ⬝ᵥ (A *ᵥ w) := by
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']

/-- The quadratic form on a concrete diagonal matrix and vector. -/
example : Matrix.toQuadraticForm' (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ)))
    (WithLp.ofLp (pt 3)) = 18 := by
  simp only [toQuadraticForm'_apply, pt, WithLp.ofLp_toLp,
    Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
  norm_num

private theorem hA2_psd :
    (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))).PosSemidef := by
  have hpd : (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro _
    norm_num
  exact hpd.posSemidef

private theorem hqdiag (v : EuclideanSpace ℝ (Fin 1)) :
    Matrix.toQuadraticForm' (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ)))
      (WithLp.ofLp v) = 2 * ((WithLp.ofLp v) 0) ^ 2 := by
  simp only [toQuadraticForm'_apply, Matrix.mulVec_diagonal, dotProduct,
    Fin.sum_univ_one]
  ring

private theorem hmem0 : pt 0 ∈ Metric.closedBall (pt 0) 1 := by
  rw [Metric.mem_closedBall, dist_pt]
  norm_num

/-- An explicit generalized projection onto the unit interval. -/
private theorem hproj23 : IsGenProj (Metric.closedBall (pt 0) 1)
    (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) (pt 3) (pt 1) := by
  have hmem1 : pt 1 ∈ Metric.closedBall (pt 0) 1 := by
    rw [Metric.mem_closedBall, dist_pt]
    norm_num
  refine ⟨hmem1, ?_⟩
  intro z hz
  have hz0 : (WithLp.ofLp z) 0 ≤ 1 := by
    have h2 := (coord_mem_ball 0 z hz).2
    linarith
  rw [hqdiag, hqdiag, coord_pt_sub 1 3, coord_sub_pt z 3]
  have hsq : ((1 : ℝ) - 3) ^ 2 ≤ ((WithLp.ofLp z) 0 - 3) ^ 2 := by
    have h2 : (2 : ℝ) ≤ -((WithLp.ofLp z) 0 - 3) := by linarith [hz0]
    have h3 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) h2 2
    rw [neg_sq] at h3
    have h4 : ((1 : ℝ) - 3) ^ 2 = (2 : ℝ) ^ 2 := by norm_num
    rw [h4]
    exact h3
  exact mul_le_mul_of_nonneg_left hsq (by norm_num)

example : IsGenProj (Metric.closedBall (pt 0) 1)
    (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) (pt 3) (pt 1) := hproj23

/-- Non-expansiveness on concrete numbers through the projection lemma. -/
example : (2 : ℝ) ≤ 18 := by
  have h := quadForm_le_of_isGenProj hA2_psd (convex_closedBall (pt 0) 1)
    hproj23 hmem0
  have hqv10 : Matrix.toQuadraticForm'
      (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ)))
      (WithLp.ofLp (pt 1 - pt 0)) = 2 := by
    rw [hqdiag, coord_pt_sub 1 0]
    norm_num
  have hqv30 : Matrix.toQuadraticForm'
      (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ)))
      (WithLp.ofLp (pt 3 - pt 0)) = 18 := by
    rw [hqdiag, coord_pt_sub 3 0]
    norm_num
  rw [hqv10, hqv30] at h
  exact h

/-- Existence of a generalized projection on a compact interval. -/
example : ∃ x, IsGenProj (Metric.closedBall (pt 0) 1)
    (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) (pt 3) x :=
  exists_isGenProj _ (isCompact_closedBall (pt 0) 1) ⟨pt 0, hmem0⟩ (pt 3)

#print axioms MathlibExt.Analysis.Convex.GeneralizedProjection.exists_isGenProj
#print axioms MathlibExt.Analysis.Convex.GeneralizedProjection.quadForm_le_of_isGenProj

private theorem hA2_pd :
    (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))).PosDef := by
  rw [Matrix.posDef_diagonal_iff]
  intro _
  norm_num

/-- The totalized projection recovers the explicit projection. -/
example : genProj (Metric.closedBall (pt 0) 1)
    (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) (pt 3) = pt 1 :=
  genProj_eq_of_isGenProj hA2_pd (isCompact_closedBall (pt 0) 1)
    (convex_closedBall (pt 0) 1) hproj23

/-- The totalized projection is a generalized projection. -/
example : IsGenProj (Metric.closedBall (pt 0) 1)
    (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) (pt 3)
    (genProj (Metric.closedBall (pt 0) 1)
      (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) (pt 3)) :=
  genProj_spec hA2_pd (isCompact_closedBall (pt 0) 1) ⟨pt 0, hmem0⟩ (pt 3)

/-- The totalized projection lies in the set. -/
example : genProj (Metric.closedBall (pt 0) 1)
    (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) (pt 3) ∈
    Metric.closedBall (pt 0) 1 :=
  genProj_mem hA2_pd (isCompact_closedBall (pt 0) 1) ⟨pt 0, hmem0⟩ (pt 3)

/-- Zero fallback when positive definiteness fails. -/
example : genProj {pt 1} 0 (pt 3) = 0 := by
  have h0 : ¬ (0 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    intro h
    have hdet := h.det_pos
    simp at hdet
  have hneg : ¬ (IsCompact ({pt 1} : Set (EuclideanSpace ℝ (Fin 1))) ∧
      ({pt 1} : Set (EuclideanSpace ℝ (Fin 1))).Nonempty ∧
      (0 : Matrix (Fin 1) (Fin 1) ℝ).PosDef) := by
    rintro ⟨-, -, hA⟩
    exact h0 hA
  unfold genProj
  rw [dite_eq_right hneg]

/-- Zero fallback when nonemptiness fails. -/
example : genProj ∅ (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) (pt 3) = 0 := by
  have hneg : ¬ (IsCompact (∅ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (∅ : Set (EuclideanSpace ℝ (Fin 1))).Nonempty ∧
      (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))).PosDef) := by
    rintro ⟨-, hne, -⟩
    exact Set.not_nonempty_empty hne
  unfold genProj
  rw [dite_eq_right hneg]

/-- Zero fallback when compactness fails. -/
example : genProj Set.univ (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) (pt 3) = 0 := by
  have hnc : ¬ IsCompact (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro h
    obtain ⟨C, hC⟩ := h.isBounded.subset_ball (pt 0)
    have hmem : pt (C + 1) ∈ Metric.ball (pt 0) C := hC (Set.mem_univ _)
    rw [Metric.mem_ball, dist_pt] at hmem
    have h4 : C + 1 - 0 < C := (abs_lt.mp hmem).2
    linarith
  have hneg : ¬ (IsCompact (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (Set.univ : Set (EuclideanSpace ℝ (Fin 1))).Nonempty ∧
      (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))).PosDef) := by
    rintro ⟨hK, -, -⟩
    exact hnc hK
  unfold genProj
  rw [dite_eq_right hneg]

/-- Composition measurability for constant matrix and point maps. -/
example : Measurable fun _ : ℝ => genProj (Metric.closedBall (pt 0) 1)
    (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) (pt 3) :=
  measurable_genProj_comp (convex_closedBall (pt 0) 1) measurable_const
    measurable_const

/-- Global joint measurability of the totalized projection. -/
example : Measurable
    (Function.uncurry (genProj (Metric.closedBall (pt 0) 1))) :=
  measurable_genProj (convex_closedBall (pt 0) 1)

/-- The positive definite matrices form a measurable set. -/
example : MeasurableSet {A : Matrix (Fin 1) (Fin 1) ℝ | A.PosDef} :=
  MathlibExt.Analysis.Matrix.Measurable.measurableSet_posDef

/-- Matrix inversion is measurable. -/
example : Measurable (Inv.inv :
    Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ) :=
  MathlibExt.Analysis.Matrix.Measurable.measurable_matrix_inv

#print axioms MathlibExt.Analysis.Convex.GeneralizedProjection.eq_of_isGenProj
#print axioms MathlibExt.Analysis.Convex.GeneralizedProjection.existsUnique_isGenProj
#print axioms MathlibExt.Analysis.Convex.GeneralizedProjection.genProj_spec
#print axioms MathlibExt.Analysis.Convex.GeneralizedProjection.genProj_mem
#print axioms MathlibExt.Analysis.Convex.GeneralizedProjection.genProj_eq_of_isGenProj
#print axioms MathlibExt.Analysis.Convex.GeneralizedProjection.continuous_genProj_posDef
#print axioms MathlibExt.Analysis.Convex.GeneralizedProjection.measurable_genProj_posDef
#print axioms MathlibExt.Analysis.Convex.GeneralizedProjection.measurable_genProj_comp
#print axioms MathlibExt.Analysis.Convex.GeneralizedProjection.measurable_genProj
#print axioms MathlibExt.Analysis.Matrix.Measurable.measurableSet_posDef
#print axioms MathlibExt.Analysis.Matrix.Measurable.measurable_matrix_inv

end MathlibExt.Analysis.Convex.GeneralizedProjectionTest
