/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PairedCareLiability
import Mathlib.Tactic

open MathlibExt.GameTheory.PairedCareLiability

example : total 0 (fun _ => 0)=0 := by simp [total]
