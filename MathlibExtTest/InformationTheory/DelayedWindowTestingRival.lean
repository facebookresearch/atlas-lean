/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DelayedWindowTestingRival
import Mathlib.Tactic

open InformationTheory Set

-- For rate two and null survival 1/8 across the gate, the immediate window loses.
-- Only start survival 4/9 achieves separation 7/36.
example (x : ℝ) (xi : x∈Icc (0:ℝ) 1) :
    |(63/64)*x^2-(7/8)*x|=7/36 ↔ x=4/9 := by
  obtain ⟨z,_,root,_,spec⟩ := delayed_window_testing_rival (fun _ : Unit => (1:ℝ))
    (by intro; norm_num) (by simp) (fun _ => 0) (1/8) (by constructor <;> norm_num)
  norm_num at root
  have zz : z=4/9 := by linarith only [root]
  subst z; have h := (spec x xi).2
  convert h using 1 <;> norm_num
