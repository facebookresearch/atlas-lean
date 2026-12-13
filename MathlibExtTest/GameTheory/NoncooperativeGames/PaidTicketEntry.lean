/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.PaidTicketEntry
import Mathlib.Tactic

open MathlibExt.GameTheory.PaidTicketEntry

example : payoff 6 1 2=payoff 6 2 2 := by norm_num [payoff]
