/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReplicateRangePhaseRecovery
import Mathlib.Tactic

open InformationTheory

-- Pair and triple full-range probabilities 3/50 and 18/125 force the
-- middle mass to be 3/5, even though the endpoint ordering remains hidden.
example (a b c : ℝ) (ha : 0<a) (hb : 0≤b) (hc : 0<c) (norm : a+b+c=1) :
    let full := fun n : ℕ => (a+b+c)^n-(a+b)^n-(b+c)^n+b^n
    full 2=3/50 → full 3=18/125 → b=3/5 := by
  intro full pair triple
  have h : 2*full 3/(3*full 2)-1=b := (replicate_range_phase_recovery a b c ha hb hc norm).2.2.1
  rw [pair,triple] at h; norm_num at h; exact h.symm
