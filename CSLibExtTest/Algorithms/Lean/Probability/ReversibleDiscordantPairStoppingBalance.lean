/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.ReversibleDiscordantPairStoppingBalance
public meta import CSLibExt.Algorithms.Lean.Probability.ReversibleDiscordantPairStoppingBalance

import Mathlib.Tactic
open PairStop

private def K (i j : Fin 3) : ℚ :=
  if i = 2 ∨ j = 2 then 1/3 else if i = j then 5/12 else 1/4

example : K 0 0 ≠ K 2 2 := by norm_num [K]
example (i : Fin 3) : (∑ j, K i j * K j j) = 7/18 := by
  fin_cases i <;> norm_num [Fin.sum_univ_three,K]
example (i : Fin 3) : (∑ j, K i j) = 1 := by
  fin_cases i <;> norm_num [Fin.sum_univ_three,K]
