/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.QuadraticSwapBiasAliases
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (m : ℝ) (hm : |m|<1) :
    let A := fun (b u v : ℝ) m => (1+m)^2/4*(b+u+v)^2+(1-m)^2/4*(b-u-v)^2+
      (1-m^2)/4*((b+u-v)^2+(b-u+v)^2)
    A 4 4 (-3) m=A 1 6 (-2) m := by
  intro A
  have h := quadratic_swap_bias_aliases 4 4 (-3) 1 6 (-2)
  have z := h.mpr (Or.inr ⟨Or.inl ⟨by norm_num,by norm_num⟩,by norm_num⟩) m hm
  obtain ⟨l,r⟩ := abs_lt.mp hm; have p : 0<1-m^2 := by nlinarith only [mul_pos (sub_pos.mpr r) (by linarith only [l] : 0<1+m)]
  change 2*(1-m^2)*A 4 4 (-3) m/(2*(1-m^2))=2*(1-m^2)*A 1 6 (-2) m/(2*(1-m^2)) at z
  exact mul_left_cancel₀ (mul_pos two_pos p).ne' ((div_left_inj₀ (mul_pos two_pos p).ne').mp z)
