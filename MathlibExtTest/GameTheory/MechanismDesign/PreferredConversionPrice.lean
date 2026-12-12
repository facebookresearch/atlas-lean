/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PreferredConversionPrice
import Mathlib.Tactic

open MathlibExt.GameTheory.PreferredConversionPrice

example : (outcome 1 3 (fun _ : Unit => 1) (fun _ => 1) (fun _ => true)).1 = 3 / 2 := by
  norm_num [outcome]
