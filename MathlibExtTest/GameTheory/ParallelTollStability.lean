/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ParallelTollStability
import Mathlib.Tactic

open MathlibExt.GameTheory.ParallelTollStability

example : (1 / 2 : ℝ) - (1 - 1 / 3) / 2 = 1 / 6 := by norm_num
example : ((1 / 6 : ℝ) ^ 2 + (-1 / 6 : ℝ) ^ 2) = (1 / 3 : ℝ) ^ 2 / 2 := by norm_num

/-- At toll `t = 1` on the second route, the flow with the second route unused is an exact
certificate, specialised from `two_links`. -/
example : Cert {z : Bool → ℝ | (∀ i, 0 ≤ z i) ∧ z false + z true = 1} (fun _ => 1) (fun _ => 0)
    (fun i => if i then 1 else 0) (fun i => if i then 0 else 1) 0 := by
  have h := (two_links 1 (by constructor <;> norm_num)).2.1
  convert h using 2; split_ifs <;> norm_num
