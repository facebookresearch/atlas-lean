/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.SingleMarkerWindowGapSumInverse
public meta import MathlibExt.Combinatorics.Words.SingleMarkerWindowGapSumInverse

open GapWindow
example : let g := fun i : Fin 4 => 2^i.val
    let p := ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3)
    let q := ((Equiv.swap (1 : Fin 4) 2).trans p).trans (Equiv.swap 1 2)
    spectrum g p≠spectrum g q := by
  intro g p q eq
  have h := (identify g p q).1.mp eq 3
  exact (by decide : (Finset.univ.filter (fun i => g i+g (p i)=3)).card ≠
    (Finset.univ.filter (fun i => g i+g (q i)=3)).card) h
