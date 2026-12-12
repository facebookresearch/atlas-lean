/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.PrefixHierarchyAlphabetInventory
public meta import MathlibExt.Combinatorics.Words.PrefixHierarchyAlphabetInventory

open PrefixNames
private def levels (k : Nat) (i : Bool) := if k=0 then false else i
example : Fits (h:=1) levels (fun _ i => i) := by
  intro k hk i j; have split : k=0 ∨ k=1 := by omega
  rcases split with rfl|rfl
  · simp [levels]
  · constructor
    · intro e t _; simpa [levels] using e
    · intro same; exact same 0 (by decide)
