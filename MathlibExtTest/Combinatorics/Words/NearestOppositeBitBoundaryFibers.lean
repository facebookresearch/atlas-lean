/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.NearestOppositeBitBoundaryFibers
public meta import MathlibExt.Combinatorics.Words.NearestOppositeBitBoundaryFibers

open OppositeGap Finset
#guard sites {0,2} == sites {0,1,2}
#guard sites {0,1} != sites {0}

example : let x := fun i : Nat => decide (i%2=1)
    let y := fun i : Nat => decide (i=1 ∨ i=2)
    (∀ i ≤ 3,∀ r,near x 3 i r ↔ near y 3 i r) ∧ mask 3 x≠mask 3 y := by
  intro x y; exact ⟨((fiber 3 x).1 y).2 (by decide),by decide⟩
