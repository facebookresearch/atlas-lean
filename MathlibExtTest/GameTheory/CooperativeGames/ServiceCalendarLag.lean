/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.ServiceCalendarLag
import Mathlib.Tactic

open MathlibExt.GameTheory.ServiceCalendarLag

example : lag 2 5 (fun i => (2 * i + 1) / 5) 1 3=1 := by decide
