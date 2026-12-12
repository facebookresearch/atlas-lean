/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.BigBangAncestralReconstruction

/-! # Truncation and restriction tests for the unit-edge fork -/

@[expose] public section

open Phylogenetics.AncestralReconstruction

-- The first tree has one leaf; after three additions there are four tips but only two
-- distinguishable at depth one. Truncating at depth two instead retains every tip.
example : forkTips 0 = {[0]} := by decide
example : (forkTips 3).card = 4 := by decide
example : (forkTips 3).image (List.take 1) = {[0], [1]} := by decide
example : (forkTips 3).image (List.take 2) = forkTips 3 := by decide

-- Each of the original configurations is retained when a new leaf is added.
example (n : ℕ) : forkTips n ⊆ forkTips (n + 1) := forkTips_geometry.1 (Nat.le_succ n)
