/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.RemainderSeatRun
import Mathlib.Tactic

open MathlibExt.GameTheory.RemainderSeatRun

example : seats ![10, 11, 4] 3 2=1 := by decide
