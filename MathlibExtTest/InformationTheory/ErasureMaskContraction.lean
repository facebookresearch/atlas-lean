/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ErasureMaskContraction
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open InformationTheory Real Set

-- Repeating each source bit in both coordinates attains the block bound.
example := (erasure_mask_contraction 2 (fun z : Bool => fun _ => z)
  (fun z => if z then (1:ℝ) else 0) (fun _ => (1:ℝ)/2)
  (by intro z; cases z <;> norm_num) (by norm_num) (by norm_num) (by norm_num)
  (fun x => x*log x) convexOn_mul_log (by simp) (t := 1/2) (by constructor <;> norm_num)).2.2
  (fun _ => Function.injective_id)
