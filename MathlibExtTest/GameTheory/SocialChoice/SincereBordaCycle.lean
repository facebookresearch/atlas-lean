/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.SincereBordaCycle
import Mathlib.Tactic

open MathlibExt.GameTheory.SincereBordaCycle

example : winner ![1, 3, 4, 2]=0 ∧ winner ![1, 5, 4, 2]=2 := by decide
