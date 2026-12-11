/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.HammingBudgetEntropy

open InformationTheory Real

-- An optimizer for four coordinates at bias one quarter has expected weight exactly one.
example : let bit := fun b : Bool => if b then (1 : ℝ) / 4 else 1 - 1 / 4
    (∑ x : Fin 4 → Bool, (∏ i, bit (x i)) * ∑ i, if x i then (1 : ℝ) else 0) = 1 := by
  simpa using (hamming_budget_entropy 4 (1 / 4) (by norm_num) (by norm_num)).2.1
