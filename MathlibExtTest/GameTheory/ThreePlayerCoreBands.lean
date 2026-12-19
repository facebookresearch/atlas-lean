/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ThreePlayerCoreBands
import Mathlib.Tactic

open MathlibExt.GameTheory.ThreePlayerCoreBands

example : ∃ x, Fits (fun _ => 0) (fun _ => 1) 1 (1 / 3) x := by
  rw [(radius ..).1]; norm_num [Fin.sum_univ_three, Finset.sup'_le_iff]
