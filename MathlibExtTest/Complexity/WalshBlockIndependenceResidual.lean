/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshBlockIndependenceResidual
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {m n : ℕ} (d : BoolCube m → BoolCube n → ℝ) (nn : ∀ x y,0≤d x y)
    (mass : (𝔼 x,𝔼 y,d x y)=1) (ind : ∀ x y,d x y=(𝔼 z,d x z)*(𝔼 z,d z y))
    (S : Finset (Fin m)) (T : Finset (Fin n)) (hs : S.Nonempty) (ht : T.Nonempty) :
    (𝔼 x,𝔼 y,d x y*cubeChi m S x*cubeChi n T y)=
      boolFourierCoeff m (fun x => 𝔼 y,d x y) S*boolFourierCoeff n (fun y => 𝔼 x,d x y) T := by
  exact sub_eq_zero.mp ((walsh_block_independence_residual d nn mass).2.2.2.2.2.mp ind S hs T ht)
