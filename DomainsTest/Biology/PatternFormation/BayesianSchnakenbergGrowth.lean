/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.BayesianSchnakenbergGrowth

/-! The stationary and growing cases give different dilution and diffusion coefficients. -/

open Biology.BayesianSchnakenbergGrowth
open scoped ContDiff

example (t : ℝ) : growthScale 1 1 0 t = 1 := by
  simp [growthScale_zeroCoordinate]

example : deriv (fun t : ℝ ↦ (1 + t) ^ 2) 1 / (1 + 1 : ℝ) ^ 2 = 1 := by
  have h := relativeVolumeRate 2 ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).add (hasDerivAt_id' 1))
    (by norm_num)
  norm_num at h ⊢
  exact h

example {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    Laplacian.laplacian f (2 * x) = Laplacian.laplacian (fun z ↦ f (2 * z)) x / 4 := by
  have h := laplacian_dilation hf (by norm_num : (0 : ℝ) < 2) x
  norm_num [smul_eq_mul] at h ⊢
  exact h

-- The different constant coordinates give exactly the same observed path.
example {T R : ℝ} (hT : 0 < T) (hR : 0 < R) (c : ℝ) :
    physicalGrowthProfile hT hR (ContinuousMap.const unitInterval c) =
      physicalGrowthProfile hT hR 0 := by
  ext t
  change growthScale T R (ContinuousMap.const unitInterval c) t = growthScale T R 0 t
  simp [growthScale, logPrimitive]

-- Even the zero field cannot pass the boundary predicate on an unbounded spatial domain.
example (T : ℝ) : ¬ NoFluxBalance (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) T 1
    (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  fun h ↦ NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 1)) h.1.2.1
