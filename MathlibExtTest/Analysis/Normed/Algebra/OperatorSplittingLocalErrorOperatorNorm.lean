/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Normed.Algebra.OperatorSplittingLocalErrorOperatorNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The splitting local errors for the Euclidean operator norm

The local error bounds apply to operators on `ℝ²` with the Euclidean norm, whose induced operator
norm is the spectral norm of `2 × 2` matrices.
-/

open NormedSpace MathlibExt.Analysis.Normed.Algebra.OperatorSplittingError

namespace MathlibExtTest.Analysis.Normed.Algebra.OperatorSplittingLocalErrorOperatorNorm

/-- The Lie and Strang local error bounds for operators on the Euclidean plane. -/
public theorem euclidean_plane_local_errors (A B : EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2)) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h : ℝ, |h| ≤ h₀ →
      ‖exp (h • A) * exp (h • B) - exp (h • (A + B)) - (h ^ 2 / 2) • (A * B - B * A)‖ ≤
          C * |h| ^ 3 ∧
        ‖exp ((h / 2) • A) * exp (h • B) * exp ((h / 2) • A) - exp (h • (A + B))‖ ≤
          C * |h| ^ 3 :=
  operatorNorm_local_errors A B

end MathlibExtTest.Analysis.Normed.Algebra.OperatorSplittingLocalErrorOperatorNorm
