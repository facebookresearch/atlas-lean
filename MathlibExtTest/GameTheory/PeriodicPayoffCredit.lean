/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PeriodicPayoffCredit
import Mathlib.Tactic

open MathlibExt.GameTheory.PeriodicPayoffCredit

example : reserve (fun k => if k % 2=1 then (-3 : ℝ) else 0) 2 0 = 3 := by
  apply le_antisymm
  · apply Finset.sup'_le; intro k _; fin_cases k <;> norm_num
  · unfold reserve
    let F := fun k : Fin 3 =>
      (if 0 % 2=1 then (-3 : ℝ) else 0) - (if (0 + k.val) % 2=1 then -3 else 0)
    have b := Finset.le_sup' F (Finset.mem_univ (1 : Fin 3))
    change 3 ≤ Finset.univ.sup' Finset.univ_nonempty F
    have e : F 1=3 := by norm_num [F]
    rwa [e] at b
