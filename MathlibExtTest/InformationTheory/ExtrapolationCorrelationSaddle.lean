/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExtrapolationCorrelationSaddle
import Mathlib.Tactic

open InformationTheory Set

-- At distance 8/5 and cap 1/2, checking just the two extremes misses the worst variance.
example : let V := fun s j : ℝ =>
      (1-s)^2+(1+j^2)*s^2/2+(1-j^2)*(8/5)^2/2+2*j*s*(1-s)
    ∃ h∈Ioo (0:ℝ) (1/2),let z := 2/(3-h)
      max (V z (-1/2)) (V z (1/2))<V z h := by
  intro V
  obtain ⟨h,hi,cap,_,peak,_⟩ := extrapolation_correlation_saddle (1/2) (8/5)
    (by constructor <;> norm_num) (by norm_num)
  have ne : h≠1/2 := fun e => (by norm_num : ¬(8/5:ℝ)^2*(1/2)*(3-1/2)^2≤4) (cap.mp e)
  have hu := lt_of_le_of_ne hi.2 ne; refine ⟨h,⟨hi.1,hu⟩,?_⟩
  exact max_lt (peak _ (by constructor <;> norm_num) (by linarith only [hi.1]))
    (peak _ (by constructor <;> norm_num) ne.symm)
