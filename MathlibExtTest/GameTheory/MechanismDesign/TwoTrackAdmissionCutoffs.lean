/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TwoTrackAdmissionCutoffs
import Mathlib.Tactic

open MathlibExt.GameTheory.TwoTrackAdmissionCutoffs

example : lost 1 (1 / 2) 1=5 / 8 := by norm_num [lost]
