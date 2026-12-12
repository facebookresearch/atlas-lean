/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.WeightedElasticNet

/-! # Weighted loss, rank-deficient design and zero-ridge boundary checks -/

open MathlibExt.Probability.Statistics.ElasticNet Matrix Set

-- Two distinct weights multiply the absolute slopes only: 9/2 + 2*(6+4) + 3*5/2 = 32.
example : weightedObjective (fun _ : Fin 1 => ![1, 2]) (fun _ => 3) 2 3 ![3, 4] ![-2, 1] = 32 := by
  norm_num [weightedObjective, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two]

-- Even with no rows and no absolute-value penalty, the positive ridge selects a unique fit.
example : ∃! b, IsMinOn (weightedObjective (0 : Matrix (Fin 0) Bool ℝ) 0 0 1 0) univ b :=
  existsUnique_isMinOn_weightedObjective _ _ le_rfl zero_lt_one (fun _ => le_rfl)

-- Without the ridge, identical columns give the same loss at both endpoints and their midpoint.
example : let F := weightedObjective (fun _ : Fin 1 => ![1, 1]) (fun _ => 2) 1 0 1
    F ![1, 1] = (F ![2, 0] + F ![0, 2]) / 2 := by
  norm_num [weightedObjective, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two]
