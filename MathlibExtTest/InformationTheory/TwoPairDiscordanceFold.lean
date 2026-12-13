/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoPairDiscordanceFold
import Mathlib.Tactic

open InformationTheory Set

-- A homogeneous odds pair (2,2) and a dispersed pair (1/2,5) hide a threefold dose change.
example : let F := fun t : ℝ => 4*(1+t/2)*(1+5*t)/((11/2)*(1+2*t)*(1+2*t))
    ∃! t : ℝ,0<t ∧ F t=F (3*t) := by
  intro F
  have h := (two_pair_discordance_fold 2 2 (1/2) 5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num) 3 (by norm_num)
  convert h using 1; norm_num [F,div_eq_mul_inv,mul_comm]
