/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.GradePairingMajority
import Mathlib.Tactic

open MathlibExt.GameTheory.GradePairingMajority

example : counts [(2, 0), (0, 1), (1, 2), (2, 2)]=(1, 2) := by decide
