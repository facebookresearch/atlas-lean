/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NegativeTernaryRefreshRoot
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let r : ℝ := -2/5
    let K := fun i j : Fin 3 => (1-r)/3+if i=j then r else 0
    (∀ i j,0≤K i j) ∧ ¬∃ Q : Fin 3 → Fin 3 → ℝ, (∀ i j,0≤Q i j) ∧ (∀ i,(∑ j,Q i j)=1) ∧
      ∀ i j,(∑ k,Q i k*Q k j)=K i j := by
  intro r K; constructor
  · intro i j; dsimp only [K,r]; split_ifs <;> norm_num
  · exact fun e => (by norm_num [r] : ¬ -(1/3:ℝ)≤r) ((negative_ternary_refresh_root r
      (by norm_num [r])).mp e)
