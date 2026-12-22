/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DoubleFlipLabelingRegret
import Mathlib.Tactic

open InformationTheory Set

-- Equally spaced levels have matching costs two, eight and ten; none attains the bound.
example : let loss := fun q x : ℝ => ((1/4-q)*(20-x)+q*x)/2
    ¬∃ x∈({2,8,10} : Set ℝ),∀ q∈Icc (0:ℝ) (1/4),
      loss q x-min (loss q 2) (loss q 10)≤1/2 := by
  intro loss e
  have h := (double_flip_labeling_regret 1 1 1 (1/4) 0 (1/4) (by norm_num) (by norm_num)).2.1
  norm_num only [one_pow] at h
  have bad := h.mp (by convert e using 1; norm_num [loss])
  norm_num at bad
