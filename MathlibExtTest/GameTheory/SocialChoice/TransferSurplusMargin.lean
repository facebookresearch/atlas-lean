/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.TransferSurplusMargin
import Mathlib.Tactic

open MathlibExt.GameTheory.TransferSurplusMargin

example : possible 3 3 1 2 1 0 ∧ ¬possible 3 3 0 2 1 0 := by norm_num [possible]
