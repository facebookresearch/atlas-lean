/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PacedStandingBid
import Mathlib.Tactic

open MathlibExt.GameTheory.PacedStandingBid

example : regret 10 4 6=2 := by norm_num [regret]
