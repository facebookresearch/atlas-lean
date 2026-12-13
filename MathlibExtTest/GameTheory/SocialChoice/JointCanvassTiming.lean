/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.JointCanvassTiming
import Mathlib.Tactic

open MathlibExt.GameTheory.JointCanvassTiming

example : outlay (3 / 2) 2 1 1=5 / 2 ∧ outlay (3 / 2) 2 1 2=3 := by norm_num [outlay]
