/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ApprovalRadiusElectorate
import Mathlib.Tactic

open MathlibExt.GameTheory.ApprovalRadiusElectorate

example : margin (fun _ => 3) (fun _ => 1) 1=4 := by decide
