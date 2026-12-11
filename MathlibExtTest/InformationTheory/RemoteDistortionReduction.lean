/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.RemoteDistortionReduction
import Mathlib.Tactic.NormNum

open InformationTheory

-- Decode each bit as the other observation: the reduction does not assume a letterwise encoder.
example := remote_distortion_reduction (I := Fin 2) (X := Bool) (Y := Bool)
  (fun y x => if x = y then (3 : ℝ) / 4 else 1 / 4) (fun y => if y 0 = y 1 then 1 / 2 else 0)
  (by intro y; cases y <;> norm_num) (fun x z : Bool => if x = z then (0 : ℝ) else 1)
  id (fun y i => y (1 - i))
