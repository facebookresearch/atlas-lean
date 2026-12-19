/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryUniformClippingRadius
import Mathlib.Tactic

-- No gain for an unclipped observation attains the squared loss of the interior optimum.
example (g : ℝ) : 9/4 < 5-15*g+65/3*g^2 := by
  have h := @InformationTheory.binary_uniform_clipping_radius 1 4 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) g
  norm_num at h ⊢
  rcases h with ⟨le,ne⟩
  exact lt_of_le_of_ne (by linarith only [le]) (fun e => ne (by linarith only [e]))
