/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.DoubleMajoritySwitch
import Mathlib.Tactic

open MathlibExt.GameTheory.DoubleMajoritySwitch

example : passes (fun i : Bool => if i then {1, 2} else {3}) (fun _ => 1) 2 2 {1, 3} := by
  unfold passes; decide
