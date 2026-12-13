/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JointRefundReviewEscalation
import Mathlib.Tactic

open MathlibExt.GameTheory.JointRefundReviewEscalation

example : net 1 (fun _ : ℕ => 1 / 2) (fun _ => 3 / 2) {0, 1}=0 := by norm_num [net]
