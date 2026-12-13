/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CombinatorialGames.FourCouponDraft
import Mathlib.Tactic

open MathlibExt.GameTheory.FourCouponDraft

example : guarantees 2 1 0 1=(3, 2) ∧ guarantees 1 0 1 2=(2, 3) := by norm_num [guarantees]
