/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoTrialCoinMixtureProjection
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (a b : ℝ) (hb : 0<b) (ba : b<a) (bc : 0<1-2*a+b) (v : a^2≤b) :
    let score := fun x y : ℝ => (1/8)*log (1-2*x+y)+(3/4)*log (2*(x-y))+(1/8)*log y
    score a b=score (1/2) (1/4) ↔ a=1/2 ∧ b=1/4 := by
  intro score
  have h := (two_trial_coin_mixture_projection (1/2) (1/8) (by norm_num) (by norm_num)
    (by norm_num)).2.2.1 a b ⟨hb,ba,bc,v⟩
  norm_num at h; norm_num [score]; exact h.2
