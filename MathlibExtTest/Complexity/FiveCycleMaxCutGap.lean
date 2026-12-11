/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiveCycleMaxCutGap

open MathlibExt.Combinatorics.Optimization.GoemansWilliamson Finset
open scoped BigOperators

-- The relaxed certificate actually beats every integral cut, not just a particular cut.
example : let w := fun i j : Fin 5 => if i+1 = j ∨ j+1 = i then (1 : ℝ) else 0
    ∃ Y : Matrix (Fin 5) (Fin 5) ℝ, SDPFeasible Y ∧
      ∀ S : Finset (Fin 5), cutWeight w S / 5 < sdpObjective w Y / 5 := by
  intro w
  obtain ⟨upper, Y, hY, val, gap⟩ := five_cycle_max_cut_gap
  refine ⟨Y, hY, fun S => ?_⟩
  exact ((upper.2 ⟨S, rfl⟩).trans_lt gap).trans_eq val.symm
