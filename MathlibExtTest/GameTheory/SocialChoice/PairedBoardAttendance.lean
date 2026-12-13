/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.PairedBoardAttendance
import Mathlib.Tactic

open MathlibExt.GameTheory.PairedBoardAttendance

example : passes (Equiv.refl (Fin 2)) (fun _ => 1 / 2) (fun _ => 1 / 2)=7 / 16 := by
  norm_num [passes, Fin.prod_univ_two]
