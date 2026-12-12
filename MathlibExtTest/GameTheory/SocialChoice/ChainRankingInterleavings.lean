/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ChainRankingInterleavings
import Mathlib.Tactic

open MathlibExt.GameTheory.ChainRankingInterleavings

example : (table (fun _ _ => 0) (fun _ _ => 0) 1 1).2.card=2 := by
  have z := count (fun _ _ => 0) (fun _ _ => 0) 0 0
  simp only [table.eq_2, table.eq_3, table.eq_1] at z
  simpa using z
