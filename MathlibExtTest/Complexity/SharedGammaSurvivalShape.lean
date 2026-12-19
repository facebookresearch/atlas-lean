/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharedGammaSurvivalShape
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (k a b : ℝ) (pk : 0<k) (pa : 0<a) (pb : 0<b)
    (m : (1+a)^(-k)=(1/4:ℝ)) (n : (1+b)^(-k)=(1/9:ℝ))
    (j : (1+(a+b))^(-k)=(1/16:ℝ)) : k=2 ∧ a=1 ∧ b=2 := by
  have h := shared_gamma_survival_shape k 2 a b 1 2 pk (by norm_num) pa pb
    (by norm_num) (by norm_num) (m.trans (by norm_num [Real.rpow_neg]))
    (n.trans (by norm_num [Real.rpow_neg]))
  exact h.2.mp (j.trans (by norm_num [Real.rpow_neg]))
