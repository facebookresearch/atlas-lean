/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshMaskLeakage
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (A : Finset (BoolCube n)) (B : Finset (Finset (Fin n)))
    (x y : BoolCube n) (hx : x ∈ A) (hy : y ∉ A)
    (cross : (∑ S ∈ B, cubeChi n S x*cubeChi n S y) ≠ 0) :
    (∑ S ∈ B, ∑ T ∈ Bᶜ, (boolFourierCoeff n (fun u => if u∈A then cubeChi n S u else 0) T)^2)
      ≠ 0 := fun no => cross ((walsh_mask_leakage A B).2.mp no x hx y hy)
