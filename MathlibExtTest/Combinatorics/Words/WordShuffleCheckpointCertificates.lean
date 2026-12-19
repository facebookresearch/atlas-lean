/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.WordShuffleCheckpointCertificates
public meta import MathlibExt.Combinatorics.Words.WordShuffleCheckpointCertificates

import Mathlib.Tactic.IntervalCases

open WeaveCheck
example : Valid [true] [true] [true,true] (fun t => min t 1) := by
  refine ⟨rfl,rfl,rfl,?_⟩; intro t h; simp at h; interval_cases t <;> decide

private def left (t : Nat) := min t 1
private def right (t : Nat) := min (t-1) 1
private theorem rightOk : Valid [true] [true] [true,true] right := by
  refine ⟨rfl,rfl,rfl,?_⟩; intro t h; simp at h; interval_cases t <;> decide
example : ∃ g,Valid [true] [true] [true,true] g ∧ g 0=left 0 ∧ g 2=left 2 ∧ g 1≠left 1 :=
  ⟨right,rightOk,rfl,rfl,by decide⟩
