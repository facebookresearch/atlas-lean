/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.BranchingCoalescingOffspringLaw
import Mathlib.Tactic.NormNum

/-! # Checks for the branching–coalescing color law -/

@[expose] public section

open Phylogenetics.BranchingCoalescing

private def unitRates : Rates := ⟨1, 1, 1, by norm_num, by norm_num, by norm_num⟩

example : (∑' n, unitRates.offspring 0 n) = 1 := (unitRates.offspring 0).tsum_coe
