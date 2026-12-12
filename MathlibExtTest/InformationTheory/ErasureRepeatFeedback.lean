/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ErasureRepeatFeedback

open InformationTheory Finset Real

-- A two-bit message and three fair-erasure uses fail for exactly zero or one visible uses.
example := by
  have h := erasure_repeat_feedback 3 [true,false] (1/2) (by constructor <;> norm_num)
  have tail := h.2.1
  norm_num [Finset.sum_range_succ] at tail
  exact tail
