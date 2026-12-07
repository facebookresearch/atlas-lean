/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.LeastSquares
import MathlibExt.Analysis.Convex.LinearProgrammingDuality

/-! # Attainment of nonnegative least squares -/

@[expose] public noncomputable section

namespace Cslib.MachineLearning.LeastSquares

open Matrix

/-- For any real `m × K` design matrix `A` with finite `K` and any real response `y`, some
`u ≥ 0` minimizes `rss A y u = ∑ j, (y j − ∑ k, A j k * u k)²` among all `u ≥ 0`.
Neither full rank, nonzero columns, a bound on the coefficients, nor uniqueness is required. -/
theorem exists_nnls {m : ℕ} {K : Type*} [Fintype K] (A : Matrix (Fin m) K ℝ) (y : Fin m → ℝ) :
    ∃ u : K → ℝ, 0 ≤ u ∧ IsMinOn (rss A y) (Set.Ici 0) u := by
  classical
  let col (k : K) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Aᵀ k)
  let cone := PointedCone.hull ℝ (Set.range col)
  -- The feasible predictions are exactly the nonnegative combinations of the columns.
  have predict (c : K → Nonneg ℝ) : ∑ k, c k • col k = WithLp.toLp 2 (A *ᵥ fun k => (c k : ℝ)) := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_sum]
    ext j
    change (∑ k, c k • Aᵀ k) j = (A *ᵥ fun k => (c k : ℝ)) j
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm (c k : ℝ) (A j k)
  have closed : IsClosed (cone : Set (EuclideanSpace ℝ (Fin m))) := by
    simpa [cone] using PointedCone.isClosed_hull_finset (Finset.univ.image col)
  -- A nearest point exists in this closed cone, even when the coefficients are unbounded.
  obtain ⟨p, hp, hdist⟩ := closed.exists_infDist_eq_dist ⟨0, cone.zero_mem⟩ (WithLp.toLp 2 y)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hp
  have err (u : K → ℝ) : rss A y u = dist (WithLp.toLp 2 y) (WithLp.toLp 2 (A *ᵥ u)) ^ 2 := by
    rw [rss_eq_sum, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    rfl
  refine ⟨fun k => c k, fun k => (c k).2, fun v hv => ?_⟩
  let d (k : K) : Nonneg ℝ := ⟨v k, hv k⟩
  have hd : ∑ k, d k • col k ∈ cone :=
    (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).2 ⟨d, rfl⟩
  rw [predict c] at hdist
  rw [predict d] at hd
  change rss A y (fun k => (c k : ℝ)) ≤ rss A y v
  rw [err, err]
  exact pow_le_pow_left₀ dist_nonneg (hdist.symm.le.trans (Metric.infDist_le_dist_of_mem hd)) 2

end Cslib.MachineLearning.LeastSquares
