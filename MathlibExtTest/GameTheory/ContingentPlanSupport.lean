/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ContingentPlanSupport
import Mathlib.Tactic

open MathlibExt.GameTheory.ContingentPlanSupport

example : supportSize (fun _ : Bool => 1 / 2) (fun i => if i then 1 / 4 else 0)=3 := by
  have left : (Finset.univ.filter (fun i : Bool => (0 : ℝ)<(if i then 1 / 4 else 0))) = {true} := by
    ext i; cases i <;> norm_num
  have right : (Finset.univ.filter (fun i : Bool => (if i then (1 / 4 : ℝ) else 0)<1 / 2)) =
      Finset.univ := by ext i; cases i <;> norm_num
  simp only [supportSize, left, right, Finset.card_singleton, Finset.card_univ, Fintype.card_bool]
