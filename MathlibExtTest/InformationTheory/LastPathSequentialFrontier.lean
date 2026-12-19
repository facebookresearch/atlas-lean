/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LastPathSequentialFrontier
import Mathlib.Tactic

open InformationTheory

-- An all-positive run of three can change the decision, while two cannot.
-- The inspection price has a strict profitability threshold of 4/213.
example (c : ℝ) (cn : 0≤c) (V : ℕ → ℝ → ℝ → ℝ) (v₀ : ∀ x y,V 0 x y=max 0 (y-x))
    (vs : ∀ n x y,V (n+1) x y=max (max 0 (y-x))
      (V n (x*(1/3)) (y*(2/3))+V n (x*(1-1/3)) (y*(1-2/3))-c*(x+y))) :
    0<V 3 1 (1/4) ↔ c<4/213 := by
  have h := last_path_sequential_frontier (1/3) (2/3) c (by norm_num) (by norm_num)
    (by norm_num) cn V v₀ vs 2 1 (1/4) (by norm_num) (by norm_num) (by norm_num)
  rw [h,lt_max_iff]; norm_num [Finset.sum_range_succ]; constructor <;> intro w <;> linarith
