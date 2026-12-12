/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.WordBackreferenceRenaming
public meta import MathlibExt.Combinatorics.Words.WordBackreferenceRenaming

open PrevMatch
private def x (i : Nat) := i%2
#guard back x 4 == 2
#guard back (fun j => x (3+j)) 1 == 0
#guard back (fun j => x (2+j)) 2 == 2
private def y (i : Nat) := (Equiv.swap 0 1) (x i)
example : ∀ i<12,back x i=back y i := ((signature x y 12).1).2 ⟨Equiv.swap 0 1,fun _ _ => rfl⟩
