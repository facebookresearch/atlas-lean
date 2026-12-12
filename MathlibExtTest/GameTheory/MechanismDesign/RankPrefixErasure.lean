/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RankPrefixErasure
import Mathlib.Tactic

open MathlibExt.GameTheory.RankPrefixErasure

example (b : ℕ → ℝ) (h : Antitone b) (p : ℝ) :
    demand 4 b p (Finset.range 2) ≤ demand 4 b p {1, 3} :=
  (least_demand 4 2 b h p).2 _ (by decide)
