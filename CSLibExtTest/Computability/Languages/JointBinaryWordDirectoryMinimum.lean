/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.JointBinaryWordDirectoryMinimum
public meta import CSLibExt.Computability.Languages.JointBinaryWordDirectoryMinimum

open WordDirectory
#guard ([true,false] ∈ factors ({[true,false,true]} : Finset (List Bool)))
#guard ([true,true] ∉ factors ({[true,false,true]} : Finset (List Bool)))
#guard ([] ∉ factors ({[true,false,true]} : Finset (List Bool)))

private def word : List Bool := [true,true]
example : Build 2 ({word,[true]} : Finset (List Bool)) := by
  have one : Build 1 ({[true]} : Finset (List Bool)) := Build.leaf true Build.empty
  exact Build.cat one (by decide : [true] ∈ ({[true]} : Finset (List Bool)))
    (by decide : [true] ∈ ({[true]} : Finset (List Bool)))
example : ¬∃ D : Finset (List Bool),Closed D ∧ [] ∈ D := by
  rintro ⟨D,h,m⟩; exact (h [] m).1 rfl
