/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TwoColumnDominance
import Mathlib.Tactic

open MathlibExt.GameTheory.TwoColumnDominance

example : Witness (fun i : Bool => if i then 3 else -1) (fun i => if i then -2 else 2) := by
  exact Or.inr ⟨true, false, by norm_num⟩
