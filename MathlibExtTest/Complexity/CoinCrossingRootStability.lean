/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CoinCrossingRootStability
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example : ∃! x : ℝ, 3 * exp (2*x) = 12 := by
  have h := coin_crossing_root_stability (I := Unit) (J := Unit) (fun _ => 2) (fun _ => 0)
    (fun _ => 3) (fun _ => 12) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
  obtain ⟨s, eq, unique, _⟩ := h.2
  refine ⟨s, by simpa using eq, fun t ht => (unique t).mp ?_⟩
  simpa using ht
