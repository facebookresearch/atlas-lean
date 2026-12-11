/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.BinomialCatastropheExtinction
import Mathlib.Tactic.NormNum

@[expose] public section

open BinomialCatastrophe

/-- At birth rate `1/32` and survival probability `1/2` the subcritical hypothesis holds,
and the published expression, with its parameters unexpanded, is below the actual mean.

Sources: Duque et al., J. Stat. Mech. (2023) 103501, Theorem 2.3(i),
https://doi.org/10.1088/1742-5468/acf8bc (expression); comparison derived here. -/
example : let l : ℝ := 1 / 32; let p : ℝ := 1 / 2
    p < 2 / (l + 2) ∧
      ENNReal.ofReal (((l * p + 1) * (l * p + 2)) / (l * p ^ 2 * (l + 1)) *
        Real.log (((1 - p) * (l * p + 2)) / ((1 - p) * (l * p + 2) - l * p ^ 2 * (l + 1)))) <
        binaryTreeMean (1 / 32) ⟨1 / 2, by constructor <;> norm_num⟩ := by
  dsimp only
  constructor
  · norm_num
  · convert logarithmic_expression_lt_binaryTreeMean using 1
    norm_num
