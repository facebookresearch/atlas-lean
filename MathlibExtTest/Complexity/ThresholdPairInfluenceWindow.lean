/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThresholdPairInfluenceWindow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (res : BoolCube n → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    let f := fun x (u v : Bool) => decide (0≤res x+a*cubeVal u+a*cubeVal v)
    (𝔼 x,𝔼 u,𝔼 v,if f x u v≠f x (!u) v then (1:ℝ) else 0)=
      (𝔼 x,𝔼 u,𝔼 v,if f x u v≠f x u (!v) then (1:ℝ) else 0) := by
  intro f
  have gap := (threshold_pair_influence_window res a a ha le_rfl).1
  simpa only [sub_self,neg_zero,Set.Ico_self,Set.mem_empty_iff_false,filter_false,
    card_empty,Nat.cast_zero,zero_div,sub_eq_zero] using gap
