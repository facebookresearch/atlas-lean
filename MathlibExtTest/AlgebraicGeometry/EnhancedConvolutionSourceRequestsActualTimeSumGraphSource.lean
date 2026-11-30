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

An independent coordinate model checks the compact fiber over `(0, 1, 2)`, including the point
with output `(0, 3)` and excluding the point with output `(1, 3)`. A client uses properness of
the actual graph projection to get compact fibers over this noncompact base.
-/

set_option autoImplicit false

namespace MathlibExtTest.AlgebraicGeometry.EnhancedConvolutionSourceRequestsActualTimeSumGraphSource

open Set
open MathlibExt.AlgebraicGeometry.BorderedRealSpaceModels
open MathlibExt.AlgebraicGeometry.EnhancedIndQuotientModels
open MathlibExt.AlgebraicGeometry.BorderedRealTimeModels
open WantedExt.AlgebraicGeometry.EnhancedConvolutionSourceRequests

private noncomputable def referenceGraph : Set ((ℝ × (EReal × EReal)) × (ℝ × EReal)) :=
  closure (range (fun p : ℝ × (ℝ × ℝ) ↦ ((p.1, (↑p.2.1, ↑p.2.2)), (p.1, ↑(p.2.1 + p.2.2)))))

private noncomputable def sampleInput : ℝ × (EReal × EReal) := (0, (↑(1 : ℝ), ↑(2 : ℝ)))

example : IsCompact ((fun t : EReal ↦ (sampleInput, ((0 : ℝ), t))) ⁻¹' referenceGraph) :=
  (isClosed_closure.preimage
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))).isCompact

example : (sampleInput, ((0 : ℝ), ((3 : ℝ) : EReal))) ∈ referenceGraph := by
  apply subset_closure
  refine ⟨(0, (1, 2)), ?_⟩
  have h : (1 : ℝ) + 2 = 3 := by norm_num
  exact congrArg (fun t : ℝ ↦ (sampleInput, ((0 : ℝ), (t : EReal)))) h

example : (sampleInput, ((1 : ℝ), ((3 : ℝ) : EReal))) ∉ referenceGraph := by
  have h : referenceGraph ⊆ {p | p.1.1 = p.2.1} := by
    refine closure_minimal ?_ (isClosed_eq (continuous_fst.comp continuous_fst)
      (continuous_fst.comp continuous_snd))
    rintro _ ⟨p, rfl⟩
    rfl
  intro hp
  have h01 : (0 : ℝ) = 1 := h hp
  exact zero_ne_one h01

example (b : (doubleTimeSpace (TopCat.of ℝ)).ambient) :
    IsCompact ((graphProjection (doubleTimeSpace (TopCat.of ℝ)) (enhancedSpace (TopCat.of ℝ))
      (timeSumInterior (TopCat.of ℝ))) ⁻¹' {b}) :=
  (actual_time_sum_graph_source (TopCat.of ℝ)).proper.isCompact_preimage isCompact_singleton

end MathlibExtTest.AlgebraicGeometry.EnhancedConvolutionSourceRequestsActualTimeSumGraphSource
