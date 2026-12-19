/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.WeightedLassoPenalty
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Tests for the weighted absolute-value penalty -/

@[expose] public section

-- The first coordinate is unpenalized; the second contributes despite its negative sign.
example : WeightedLasso.penalty (fun j : Fin 2 => if j = 0 then 0 else 3)
    (fun j => if j = 0 then 100 else -2) = 6 := by
  norm_num [WeightedLasso.penalty, Fin.sum_univ_two]

-- At opposite endpoints cancellation can make the convexity inequality strict.
example : WeightedLasso.penalty (fun _ : Fin 1 => 2) (fun _ => 0) <
    (WeightedLasso.penalty (fun _ : Fin 1 => 2) (fun _ => -1) +
      WeightedLasso.penalty (fun _ : Fin 1 => 2) (fun _ => 1)) / 2 := by
  norm_num [WeightedLasso.penalty, Fin.sum_univ_one]
