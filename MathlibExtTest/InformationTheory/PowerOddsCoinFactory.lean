/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PowerOddsCoinFactory
import Mathlib.Tactic

open Finset InformationTheory

-- For triples at bias one third the output bias is one ninth; early stopping
-- costs 23/3 tosses on average rather than nine for full blocks.
example : let H : ℝ := (1/3)^3
    let T : ℝ := (2/3)^3
    let r := 1-(H+T)
    (∑' j : ℕ, r^j*H) = 1/9 ∧ (∑' j : ℕ, r^j*(23/9)) = 23/3 := by
  intro H T r
  have h := power_odds_coin_factory (1/3) (by norm_num) (by norm_num) 2
  have t : (1-1/3:ℝ) = 2/3 := by norm_num
  have cost : (1:ℝ) + ∑ i ∈ range 2, ((1/3:ℝ)^(i+1)+(1-1/3)^(i+1)) = 23/9 := by
    norm_num [sum_range_succ]
  have b := h.2.1; have c := h.2.2.1
  rw [cost] at c; rw [t] at b c
  constructor
  · convert b using 1; norm_num [H,T,r]
  · convert c using 1; norm_num [H,T,r]
