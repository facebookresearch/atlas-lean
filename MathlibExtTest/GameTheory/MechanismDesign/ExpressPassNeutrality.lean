/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExpressPassNeutrality
import Mathlib.Tactic

open MathlibExt.GameTheory.ExpressPassNeutrality

example : wait (fun _ : Unit => 2) (fun _ => 1 / 3) ∅ false = 2 / 3 := by norm_num [wait]
