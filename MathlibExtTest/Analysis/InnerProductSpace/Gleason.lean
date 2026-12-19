/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.Gleason.Finite
import MathlibExt.Analysis.InnerProductSpace.Gleason.Separable

/-! # Tests for Gleason's theorem on `ℂ³` -/

namespace MathlibExtTest.Gleason

open MathlibExt.Analysis.GleasonWanted.Analysis

-- The finite-dimensional theorem applies to `ℂ³`.
example (f : FrameFunction (EuclideanSpace ℂ (Fin 3))) :
    ∃! ρ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
      ρ.IsPositive ∧ reTr ρ = 1 ∧ ∀ P, IsOrthProj P → f.μ P = reTr (ρ * P) :=
  gleason_theorem_finite (by simp) f

-- The separable theorem applies to `ℂ³`, where the rank hypothesis is `3 ≤ 3`.
example (f : SphereFrameFunction (EuclideanSpace ℂ (Fin 3))) :
    ∃ ρ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
      ρ.IsPositive ∧ ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 3)) 1,
        f.f x = (inner ℂ (x : EuclideanSpace ℂ (Fin 3)) (ρ x)).re :=
  gleason_theorem_separable (by rw [← Module.finrank_eq_rank]; simp) f

end MathlibExtTest.Gleason
