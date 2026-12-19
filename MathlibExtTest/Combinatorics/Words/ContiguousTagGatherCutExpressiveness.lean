/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.ContiguousTagGatherCutExpressiveness
public meta import MathlibExt.Combinatorics.Words.ContiguousTagGatherCutExpressiveness

import Mathlib.Tactic
open GatherCut Finset
private def tags : Finset (Fin 4) := {0,3}
private def order (i : Fin 4) := rank tags (fun k => decide (k=1)) i
example : order 0 < order 1 ∧ order 2 < order 3 ∧ order 2 < order 1 := by decide
example (a : Fin 4 → Nat)
    (block : ∀ i ∉ tags, (∀ k ∈ tags, a i < a k) ∨ ∀ k ∈ tags, a k < a i)
    (first : a 0 < a 1) (last : a 2 < a 3) : a 2 < a 1 := by
  rcases block 1 (by decide) with l|r
  · exact False.elim ((l 0 (by decide)).not_gt first)
  rcases block 2 (by decide) with l|r'
  · exact (l 0 (by decide)).trans first
  · exact False.elim ((r' 3 (by decide)).not_gt last)
