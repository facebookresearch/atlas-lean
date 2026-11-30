/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.EnhancedConvolutionSourceRequestsActualTimeSumGraphSource

/-!
# Tests for the finite time-sum graph over the real base

The graph closure over the real base contains the output `(0, 3)` at input `(0, 1, 2)`, but
it does not contain the subtraction output `(0, -1)`. These checks and the compactness of this
fiber use the finite-fiber formula, independently of properness. A separate client uses
properness of the actual graph projection to get compact fibers over this noncompact base.
-/

set_option autoImplicit false

namespace MathlibExtTest.AlgebraicGeometry.EnhancedConvolutionSourceRequestsActualTimeSumGraphSource

open Set
open MathlibExt.AlgebraicGeometry.BorderedRealSpaceModels
open MathlibExt.AlgebraicGeometry.EnhancedIndQuotientModels
open MathlibExt.AlgebraicGeometry.BorderedRealTimeModels
open WantedExt.AlgebraicGeometry.EnhancedConvolutionSourceRequests

-- The actual target-coordinate fiber at the sample input `(0, 1, 2)`.
local notation "sampleFiberEq" =>
  timeSumGraphClosure_finite_fiber (TopCat.of ℝ) (0 : ℝ) 1 2

example := Eq.mpr
  (congrArg (fun s : Set (ℝ × EReal) ↦ ((0 : ℝ), ((3 : ℝ) : EReal)) ∈ s) sampleFiberEq)
  (by norm_num)

example := Eq.mpr
  (congrArg (fun s : Set (ℝ × EReal) ↦ ((0 : ℝ), ((-1 : ℝ) : EReal)) ∉ s) sampleFiberEq)
  (by
    simp only [mem_singleton_iff, Prod.mk.injEq, true_and, EReal.coe_eq_coe_iff]
    norm_num)

example := Eq.mpr (congrArg IsCompact sampleFiberEq) isCompact_singleton

example (b : (doubleTimeSpace (TopCat.of ℝ)).ambient) :
    IsCompact ((graphProjection (doubleTimeSpace (TopCat.of ℝ)) (enhancedSpace (TopCat.of ℝ))
      (timeSumInterior (TopCat.of ℝ))) ⁻¹' {b}) :=
  (actual_time_sum_graph_source (TopCat.of ℝ)).proper.isCompact_preimage isCompact_singleton

end MathlibExtTest.AlgebraicGeometry.EnhancedConvolutionSourceRequestsActualTimeSumGraphSource
