/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AncillaryWidthCoverageAllocation
import Mathlib.Tactic

open MeasureTheory Set InformationTheory

-- Any piecewise continuous width policy reaching marginal coverage 1/4
-- must spend at least 1/12 in mean interval length.
example (f g : ℝ → ℝ) (cf : Continuous f) (cg : Continuous g)
    (lo : ∀ w∈Icc (0:ℝ) (1/2),f w≤1) (hi : ∀ w∈Icc (1/2:ℝ) 1,0≤g w)
    (met : 1/4≤(∫ w in (0:ℝ)..1/2,2*w*f w)+(∫ w in (1/2:ℝ)..1,2*w*g w)) :
    1/12≤(∫ w in (0:ℝ)..1/2,2*w*(w*f w))+(∫ w in (1/2:ℝ)..1,2*w*(w*g w)) := by
  have law := ancillary_width_coverage_allocation (1/2) (by constructor <;> norm_num)
  have e := (law.2.2.2.2.2 f g cf cg lo hi).2 (by convert met using 1; norm_num)
  convert e using 1; norm_num
