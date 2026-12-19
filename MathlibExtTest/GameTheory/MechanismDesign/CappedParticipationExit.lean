/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CappedParticipationExit
import Mathlib.Tactic

open MathlibExt.GameTheory.CappedParticipationExit

example : pay 2 3 (1 / 4) 8=3 ∧ pay 2 3 (1 / 4) 16=4 := by norm_num [pay]
