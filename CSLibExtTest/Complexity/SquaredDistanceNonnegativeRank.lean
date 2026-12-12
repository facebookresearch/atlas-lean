/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.SquaredDistanceNonnegativeRank

open Cslib.MachineLearning.NMF Finset
open scoped BigOperators

-- For eight points a nonnegative factorization needs inner dimension at least three.
example (x : Fin 8 ↪ ℝ) : 3 ≤ nonnegRank (fun i j => (x i - x j)^2 : Matrix (Fin 8) (Fin 8) ℝ) := by
  have h := (squared_distance_rank_gap (by decide : 3 ≤ 8) x).2
  by_contra! small
  have bad := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ small)
  exact (by decide : ¬8 ≤ 2^2) (h.trans bad)
