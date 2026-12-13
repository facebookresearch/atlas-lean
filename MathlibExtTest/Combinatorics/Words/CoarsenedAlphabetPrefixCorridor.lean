/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.CoarsenedAlphabetPrefixCorridor
public meta import MathlibExt.Combinatorics.Words.CoarsenedAlphabetPrefixCorridor

import Mathlib.Tactic
open PrefixCuts Finset
example : separates ({1,3} : Finset Nat) 1 2 ∧ ¬separates ({1,3} : Finset Nat) 2 3 := by
  constructor
  · exact ⟨1,by decide⟩
  · rintro ⟨b,m,h⟩; simp at m; omega
-- A prefix equality forbids boundary 1 while the first mismatch requires 1 or 2.
example (S : Finset Nat) (before : ¬separates S 1 2) (stop : separates S 1 3) : 2 ∈ S := by
  obtain ⟨b,m,hit⟩:=stop; have out : 1 ∉ S := fun h => before ⟨1,h,by decide⟩
  norm_num at hit; have ne : b≠1 := fun e => out (e ▸ m)
  have eq : b=2 := by omega
  exact eq ▸ m
