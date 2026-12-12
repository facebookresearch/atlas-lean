/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CentralLayerInfluenceRatio
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example : (∑ i : Fin 5, ∑ S∈(univ.erase i).powerset,
    if decide (2<S.card)≠decide (2<S.card+1) then (1:ℝ) else 0)/2^4=15/8 := by
  have h := central_layer_influence_ratio.1 2 (fun j => decide (2<j))
  simp [Finset.sum_range_succ,Finset.sum_filter,Nat.choose] at h ⊢
  linarith only [h]
