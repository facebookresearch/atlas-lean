/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AffiliateEntryTransfer
import Mathlib.Tactic

open MathlibExt.GameTheory.AffiliateEntryTransfer

example : gross 15 5 2 - gross 15 4 1 = 9 / 4 := by norm_num [gross]
