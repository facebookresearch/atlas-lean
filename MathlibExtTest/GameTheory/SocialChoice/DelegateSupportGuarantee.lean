/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.DelegateSupportGuarantee
import Mathlib.Tactic

open MathlibExt.GameTheory.DelegateSupportGuarantee

example : support (fun _ : Unit => 5) (fun _ => 3) (fun _ => false) (fun _ => 2) = 3 := by
  norm_num [support]
