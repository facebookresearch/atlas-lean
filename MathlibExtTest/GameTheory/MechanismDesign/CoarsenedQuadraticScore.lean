/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CoarsenedQuadraticScore
import Mathlib.Tactic

open MathlibExt.GameTheory.CoarsenedQuadraticScore

-- Grouping the first two outcomes without pooling reference weights can increase regret.
example : let p : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]; let q : Fin 3 → ℝ := ![0, 0, 1]
    let P : Fin 2 → ℝ := ![1, 0]; let Q : Fin 2 → ℝ := ![0, 1]
    score (fun _ => 1) p p - score (fun _ => 1) p q <
      score (fun _ => 1) P P - score (fun _ => 1) P Q := by
  norm_num [score, Fin.sum_univ_three, Fin.sum_univ_two]
