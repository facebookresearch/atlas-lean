/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NormalTailMillsSandwich

open MeasureTheory ProbabilityTheory Set

-- At threshold 1, the density supplies both an upper bound and half-density lower bound.
example : gaussianPDFReal 0 1 1 / 2 ≤ (gaussianReal 0 1).real (Ioi 1) ∧
    (gaussianReal 0 1).real (Ioi 1) ≤ gaussianPDFReal 0 1 1 := by
  have h := InformationTheory.normal_tail_mills_sandwich.1 1 (by norm_num)
  norm_num at h
  exact h
