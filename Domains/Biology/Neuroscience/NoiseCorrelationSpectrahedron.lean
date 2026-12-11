/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Convex.MaximumOnExtremePoints
public import Mathlib.LinearAlgebra.Matrix.PosDef
import MathlibExt.LinearAlgebra.Matrix.MatrixFractionalConvex
import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Order.Star.Real

/-!
# Linear Fisher information and the boundary of allowed noise correlations

Fixing single-neuron variances cuts the positive semidefinite cone by affine constraints.
Linear Fisher information uses an ordinary inverse on the positive definite part. On a smaller
admissible region the boundary is that of the region, not necessarily the singular locus.
-/

@[expose] public section

open Matrix Set

namespace PopulationCode

/-- For a finite population and prescribed real marginal variances `v`, the noise-covariance
spectrahedron consists of real positive semidefinite matrices with diagonal `v`. Positive
semidefiniteness includes symmetry. The definition does not require the variances to be positive.

Sources: Hu, Zylberberg and Shea-Brown, PLoS Computational Biology 10 (2014), e1003469,
“Optimal correlations lie on boundaries”. -/
def noiseCovariances {n : ℕ} (v : Fin n → ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | A.PosSemidef ∧ A.diag = v}

/-- For a finite population with real tuning derivatives `d`, linear Fisher information at a
positive definite noise covariance `A` is `dᵀ A⁻¹ d`. The expression uses the total matrix inverse;
its value at a singular matrix is zero by convention, not a boundary information value.

Sources: Hu, Zylberberg and Shea-Brown, PLoS Computational Biology 10 (2014), Eq. (5). -/
noncomputable def linearFisherInformation {n : ℕ} (d : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := d ⬝ᵥ (A⁻¹ *ᵥ d)

/-- For a finite population with fixed real tuning derivatives `d`, linear Fisher information is
convex on the cone of real positive definite noise covariances.

Sources: Hu, Zylberberg and Shea-Brown, PLoS Computational Biology 10 (2014), Theorem 2,
Methods, Remark 4. -/
theorem convexOn_linearFisherInformation {n : ℕ} (d : Fin n → ℝ) :
    ConvexOn ℝ {A | A.PosDef} (linearFisherInformation d) := by
  constructor
  · apply convex_iff_forall_pos.mpr
    intro A hA B hB a b ha hb _
    exact (Matrix.PosDef.smul hA ha).add_posSemidef ((Matrix.PosDef.posSemidef hB).smul hb.le)
  · intro A hA B hB a b ha hb hab
    have h := Matrix.dotProduct_inv_mulVec_convex_comb_le A B hA hB d d a ha (by linarith)
    have he : 1 - a = b := by linarith
    simpa only [he, ← add_smul, hab, one_smul, smul_eq_mul, linearFisherInformation] using h

private theorem continuousOn_fisher {n : ℕ} (d : Fin n → ℝ) :
    ContinuousOn (linearFisherInformation d) {A | A.PosDef} := by
  intro A hA
  have hi : ContinuousAt Inv.inv A := continuousAt_matrix_inv A (by
    simp only [Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (Matrix.PosDef.det_pos hA).ne')
  have hq : Continuous (fun B : Matrix (Fin n) (Fin n) ℝ => d ⬝ᵥ (B *ᵥ d)) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  exact (hq.continuousAt.comp hi).continuousWithinAt

/-- Fix a finite population with real tuning derivatives `d`. On any nonempty compact convex
region `R` of positive definite noise covariances, linear Fisher information attains a maximum
at an extreme point. For every maximizer, if any feasible point has lower information, the
maximizer lies on the boundary relative to the affine span of `R`. In particular `R` may fix
the diagonal variances or impose additional convex restrictions on the noise correlations.

Sources: Hu, Zylberberg and Shea-Brown, PLoS Computational Biology 10 (2014), Theorem 2 and
Remark 4; extreme-point attainment follows by the continuous Bauer maximum principle. -/
theorem linearFisherInformation_boundary_optimality {n : ℕ} (d : Fin n → ℝ)
    {R : Set (Matrix (Fin n) (Fin n) ℝ)} (hR : Convex ℝ R) (hk : IsCompact R) (hne : R.Nonempty)
    (hpd : ∀ A ∈ R, A.PosDef) :
    (∃ A ∈ R.extremePoints ℝ, IsMaxOn (linearFisherInformation d) R A) ∧
      ∀ A ∈ R, IsMaxOn (linearFisherInformation d) R A →
        (∃ B ∈ R, linearFisherInformation d B < linearFisherInformation d A) →
          A ∈ intrinsicFrontier ℝ R := by
  have sub : R ⊆ {A | A.PosDef} := fun A hA => hpd A hA
  have hf := (convexOn_linearFisherInformation d).subset sub hR
  exact ⟨hf.exists_isMaxOn_extremePoint ((continuousOn_fisher d).mono sub) hk hne,
    fun _ hA hm hn => hf.isMaxOn_mem_intrinsicFrontier hA hm hn⟩

end PopulationCode
