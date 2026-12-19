/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.ClubOccupancyHoles
import Mathlib.Tactic

open MathlibExt.GameTheory.ClubOccupancyHoles

example : ¬stable (fun i => 2 * i + 3) {0} := by intro h; have v := h.1 0 (by simp); simp at v
