/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ScoreRoundTrip
import Mathlib.Tactic

open MathlibExt.GameTheory.ScoreRoundTrip

example : payment 1 (fun _ => 4) (fun _ => 1 / 2) = 0 := by simp [payment]
