/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SplitQuadraticMillerRabinEighteenNonwitnesses

open MetaMathlibExt Polynomial Finset

open Classical in
example :
    let f : (ZMod 7)[X] := X * (X - 1)
    let P (v : ZMod 7 × ZMod 7) := C v.1 + C v.2 * X
    let pass (v : ZMod 7 × ZMod 7) :=
      f ∣ P v ^ 3 - 1 ∨ ∃ i : Fin 4, f ∣ P v ^ (2 ^ i.val * 3) + 1
    pass (2, 2) ∧ ¬pass (1, 2) := by
  obtain ⟨H,_,_,_,_,_⟩ := split_quadratic_miller_rabin_eighteen_nonwitnesses
  exact ⟨(H (2,2)).mpr (by decide),fun L ↦ (by decide : ¬(
    ((1 : ZMod 7) ∈ ({1,2,4} : Finset (ZMod 7)) ∧ 1+2 ∈ ({1,2,4} : Finset (ZMod 7))) ∨
    ((1 : ZMod 7) ∈ ({3,5,6} : Finset (ZMod 7)) ∧ 1+2 ∈ ({3,5,6} : Finset (ZMod 7)))))
    ((H (1,2)).mp L)⟩
