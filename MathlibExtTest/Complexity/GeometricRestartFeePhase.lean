/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GeometricRestartFeePhase
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let S := fun j : ℕ => (1/2:ℝ)*(1/4)^j+(1-1/2)*(3/4)^j
    ∀ k>0, (4:ℝ)<(4/3+∑ j∈range k,S j)/(1-S k) := by
  intro S
  have r := (geometric_restart_fee_phase (1/4) (3/4) (1/2) (4/3)
    (by norm_num) (by norm_num) (by norm_num) (by constructor <;> norm_num) (by norm_num)).2.2.2.1
  intro k hk; have z := r (by norm_num) k hk
  norm_num [S] at z ⊢; exact z
