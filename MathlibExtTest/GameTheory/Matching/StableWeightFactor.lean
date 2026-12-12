/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.StableWeightFactor
import Mathlib.Tactic

open MathlibExt.GameTheory.StableWeightFactor

private def w (i j : Fin 2) : ℝ := if i=j then (if i=0 then 11 else 0) else 10
example : Stable w (Equiv.refl _) := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [w]
example : (∑ i, w i ((Equiv.swap 0 1) i)) = 20 := by norm_num [Fin.sum_univ_two, w]
