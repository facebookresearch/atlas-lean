/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.ShortestPalindromeInsertionHost
public meta import MathlibExt.Combinatorics.Words.ShortestPalindromeInsertionHost

open PalInsert
example : Plan [true,false] [false] [true,false,true] := .left true (.single false)
example : Plan [true,false] [true] [false,true,false] := .right false (.single true)
example : Plan ([] : List Nat) [] [] := .nil
example : ∃ z : List Bool,z.Palindrome ∧ [true,false].Sublist z ∧ z.length≤3 := by
  apply (step [true,false] 3).2; right; right
  exact ⟨by decide,true,[false],⟨[false],.singleton _,List.Sublist.refl _,by decide⟩,Or.inl rfl⟩
example : ¬∃ z : List Bool,z.Palindrome ∧ [true,false].Sublist z ∧ z.length≤2 := by
  rintro ⟨z,p,sub,le⟩; have eq := sub.eq_of_length (Nat.le_antisymm sub.length_le le)
  subst z; exact (by decide : ¬[true,false].Palindrome) p
