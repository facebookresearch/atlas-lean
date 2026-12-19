/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.MulticolorSafeFirstCancellations
public meta import MathlibExt.Combinatorics.Words.MulticolorSafeFirstCancellations

open ColorErase Relation
example : ReflTransGen Step ([2,0] : List Nat) [] := .single ⟨[],[],2,0,by decide,rfl,rfl⟩
example : ¬Step ([0,0] : List Nat) [] := by
  rintro ⟨p,s,a,b,ne,e,f⟩; obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp f.symm
  change [0,0]=[a,b] at e
  obtain ⟨ha,hh⟩ := List.cons.inj e
  exact ne (ha.symm.trans (List.cons.inj hh).1)

example : Step ([0,1,2,0] : List Nat) [2,0] := ⟨[],[2,0],0,1,by decide,rfl,rfl⟩
example : Step ([0,1,2,0] : List Nat) [0,0] := ⟨[0],[0],1,2,by decide,rfl,rfl⟩
