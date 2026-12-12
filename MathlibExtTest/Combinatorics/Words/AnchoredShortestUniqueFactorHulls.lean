/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.AnchoredShortestUniqueFactorHulls
public meta import MathlibExt.Combinatorics.Words.AnchoredShortestUniqueFactorHulls

open UniqueHull
private def w (i : Nat) := [0,1,0,1,2].getD i 3
example : UniqueHull.Unique w 5 (4,5) := by
  refine ⟨by decide,by decide,?_⟩; intro j le same; have h := same 0 (by decide)
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> simp [w] at *
example : ¬UniqueHull.Unique w 5 (0,2) := by
  intro h; have bad := h.2.2 2 (by decide) (by
    intro k hk; rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> decide)
  omega
example : UniqueHull.Unique w 5 (1,3) := by
  refine ⟨by decide,by decide,?_⟩; intro j le m
  have a := m 0 (by decide); have b := m 1 (by decide)
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;> simp [w] at *
