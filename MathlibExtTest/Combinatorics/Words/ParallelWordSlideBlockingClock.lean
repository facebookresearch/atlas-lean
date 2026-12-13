/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.ParallelWordSlideBlockingClock
public meta import MathlibExt.Combinatorics.Words.ParallelWordSlideBlockingClock

open SlideClock
-- The same rank-by-time difference can be harmless with one unit of error at both ends.
example : ∃ v,legal v ∧ ∀ j : Bool,(if j then 2 else 0)≤v (if j then 2 else 0)
    (if j then 0 else 2)+1 ∧
      v (if j then 2 else 0) (if j then 0 else 2)≤(if j then 2 else 0)+1 := by
  obtain ⟨v,lv,h,_⟩ := (complete (fun j : Bool => if j then 2 else 0) (fun j => if j then 0 else 2)
    (fun j => if j then 2 else 0) 1).2 (by decide)
  exact ⟨v,lv,h⟩
-- If both measurements must be exact, the local old-gap constraint rules out the movie.
example (v : Nat → Nat → Nat) (law : legal v) (seen : v 0 2=0) : v 2 0=0 := by
  have a : v 2 0 ≤ v 1 1 := (law 1 0).2.2
  have b : v 1 1 ≤ v 0 2 := (law 0 1).2.2; omega
