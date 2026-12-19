/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.InstallmentBondDates
import Mathlib.Tactic

open MathlibExt.GameTheory.InstallmentBondDates

example : sustainable 0 (fun _ => 0) (fun _ => 0) 2 1 := ⟨by norm_num, by omega⟩
