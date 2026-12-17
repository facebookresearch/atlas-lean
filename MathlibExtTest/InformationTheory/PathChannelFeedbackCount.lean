/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PathChannelFeedbackCount

open InformationTheory

-- On an odd alphabet the unpaired last symbol contributes one more usable input.
example (k n : ℕ) := by
  have h := path_channel_feedback_count (2*k+1) n
  have last : (2*k+1+1)/2 = k+1 := by omega
  rw [last] at h
  exact h
