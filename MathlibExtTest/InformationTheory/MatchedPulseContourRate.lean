/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MatchedPulseContourRate
import Mathlib.Tactic

open InformationTheory Real

-- For a pulse of duration twice log 2 and unit decay rate the matched trailing
-- times are log 6 and twice log 2. Any positive-rate fit has this duration.
example (R D : ℝ) (Rp : 0 < R) (lo : 2*log 2≤D) (hi : D≤2*log 2)
    (h : 1-exp (-R*log 2)=(exp (R*D)-1)*exp (-R*log 6))
    (j : 1-exp (-R*(2*log 2))=(exp (R*D)-1)*exp (-R*(2*log 2))) : R=1 := by
  have p : 0 < log (2:ℝ) := log_pos (by norm_num)
  have d : 2*log (2:ℝ)=log 4 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  apply (matched_pulse_contour_rate (log 2) (log 6) (2*log 2) R D 1 (2*log 2) p
    (by rw [d]; exact (log_lt_log_iff (by norm_num) (by norm_num)).mpr (by norm_num))
    Rp (by norm_num) ⟨lo,hi,h,j⟩ ?_).1
  refine ⟨le_rfl,le_rfl,?_,?_⟩ <;> rw [d] <;>
    norm_num [neg_mul,exp_neg,exp_log]
