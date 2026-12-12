/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BernoulliEndpointChannelCenter
import Mathlib.Tactic

open Real Set InformationTheory

-- Biases 1/4 and 3/4 give an interior symmetric channel. Its exact capacity in nats is
-- log 2 minus the row entropy, and no biased output reaches it.
example : IsGreatest ((fun z : ℝ => binEntropy z - binEntropy (1/4)) '' Icc (1/4) (3/4))
      (log 2-binEntropy (1/4)) ∧
      ∀ z ∈ Icc (1/4:ℝ) (3/4), binEntropy z-binEntropy (1/4) = log 2-binEntropy (1/4) ↔
        z = 2⁻¹ := by
  have h := bernoulli_endpoint_channel_center (1/4) (3/4) (by norm_num) (by norm_num) (by norm_num)
  have symm : binEntropy (3/4) = binEntropy (1/4) := by
    rw [show (3/4:ℝ) = 1-1/4 by norm_num,binEntropy_one_sub]
  have hs : (binEntropy (3/4)-binEntropy (1/4))/(3/4-1/4) = 0 := by rw [symm]; ring
  have center : (1:ℝ)/(1+exp 0) = 2⁻¹ := by norm_num
  have a := h.2.1; have b := h.2.2.1
  simp only [hs,center,mul_zero,sub_zero,binEntropy_two_inv] at a b
  exact ⟨a,b⟩
