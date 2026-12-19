/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.AdjacentBordaClones
import Mathlib.Tactic

open MathlibExt.GameTheory.AdjacentBordaClones

example : let S := 9; let A := 12; S + (5 + 1) / 2 ≤ A ∧ ¬S + 5 ≤ A := by decide
