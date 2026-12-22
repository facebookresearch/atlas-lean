/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.ShortParityWindowAnchorCriterion
public meta import CSLibExt.Algorithms.Lean.Probability.ShortParityWindowAnchorCriterion

import Mathlib.Tactic
open ParityAnchors
-- A nonzero pair by itself cannot distinguish a simultaneous sign reversal.
example : Fits (fun x y : Bool => x≠y) (fun _ => 1/2) (fun _ => -1/2) := by
  have bound : |(-1/2 : ℚ)| ≤ 1 := by norm_num
  have product : (-1/2 : ℚ)*(-1/2)=(1/2)*(1/2) := by norm_num
  refine ⟨fun _ => bound,fun _ _ _ => product,?_⟩
  intro a b c ab bc ac; cases a <;> cases b <;> cases c <;> simp_all
