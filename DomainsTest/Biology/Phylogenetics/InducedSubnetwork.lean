/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.InducedSubnetwork

@[expose] public section

open Phylogenetics.InducedSubnetwork

private def viaMiddle : Route := ⟨4, {1, 2}, by decide, by decide⟩
private def shortcut : Route := ⟨4, {1}, by decide, by decide⟩

example : viaMiddle.Arc 1 2 ∧ ¬ viaMiddle.Arc 1 4 := by
  constructor
  · refine ⟨by decide, by decide, by decide, ?_⟩
    omega
  · intro h
    exact h.2.2.2 2 (by decide) (by decide) (by decide)

example : select {viaMiddle, shortcut} {4} = {viaMiddle, shortcut} := by decide

example : restrict (restrict {viaMiddle, shortcut} {4, 5, 6}) {4} =
    restrict {viaMiddle, shortcut} {4} := restrict_restrict _ (by decide)
