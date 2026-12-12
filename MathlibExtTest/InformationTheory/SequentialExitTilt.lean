/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SequentialExitTilt
import Mathlib.Tactic

open Finset InformationTheory

-- Start midway between zero and four with upward probability 2/3.
example (H T : ℕ → ℝ) (h0 : H 0=0) (h4 : H 4=1) (t0 : T 0=0) (t4 : T 4=0)
    (ph : ∀ j, j+2 ≤ 4 → H (j+1) = (1-2/3)*H j+(2/3)*H (j+2))
    (pt : ∀ j, j+2 ≤ 4 → T (j+1) = 1+(1-2/3)*T j+(2/3)*T (j+2)) :
    H 2 = 4/5 ∧ T 2 = 18/5 := by
  have h := sequential_exit_tilt 4 (by decide) (2/3) (by norm_num) (by norm_num)
    H T h0 h4 t0 t4 ph pt 2 (by decide)
  have a := h.1; norm_num [sum_range_succ] at a
  refine ⟨a,?_⟩; have b := h.2; rw [a] at b; norm_num at b ⊢; exact b
