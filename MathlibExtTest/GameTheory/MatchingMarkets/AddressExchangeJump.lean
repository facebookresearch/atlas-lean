/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MatchingMarkets.AddressExchangeJump
import Mathlib.Tactic

open MathlibExt.GameTheory.AddressExchangeJump

example : exchange 8 5 [5, 1, 1, 1] → 4 ∣ [5, 1, 1, 1].length := by intro _; decide
