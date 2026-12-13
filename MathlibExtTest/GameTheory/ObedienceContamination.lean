/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ObedienceContamination
import Mathlib.Tactic

open MathlibExt.GameTheory.ObedienceContamination

-- Unit baseline slack and worst slack minus two give threshold one third.
example : (1 - 1 / 3 : ℝ) * 1 + (1 / 3) * (-2)=0 ∧ (1 - 1 / 2 : ℝ) * 1 + (1 / 2) * (-2)<0 := by
  norm_num
example : Obeys (fun (_ : Unit) (b : Bool) => if b then (1 : ℝ) else -2)
    (fun b => if b then 1 else 0) := by intro j; norm_num
