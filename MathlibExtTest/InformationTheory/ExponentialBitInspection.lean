/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExponentialBitInspection
import Mathlib.Tactic

open Real Set InformationTheory

-- The mean waiting time (scaled inspection time 1) and twice that time are
-- both strictly less informative than an intermediate inspection time.
example : ∃ c ∈ Ioo (1:ℝ) 2, 1/(exp 1-1) < c*(2-c) ∧ 4/(exp 2-1) < c*(2-c) := by
  obtain ⟨c,hc,_,peak,all⟩ := exponential_bit_inspection.2
  have one := all 1 (by norm_num); have two := all 2 (by norm_num)
  have l := lt_of_le_of_ne one.1 (fun e => hc.1.ne (one.2.mp e))
  have r := lt_of_le_of_ne two.1 (fun e => hc.2.ne' (two.2.mp e))
  rw [peak] at l r
  exact ⟨c,hc,by simpa only [one_pow] using l, by convert r using 1; norm_num⟩
