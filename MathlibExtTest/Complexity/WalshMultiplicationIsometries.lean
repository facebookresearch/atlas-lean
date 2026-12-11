/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshMultiplicationIsometries
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (S : Finset (Fin n)) (g : BoolCube n → ℝ) :
    (∑ T, |boolFourierCoeff n (fun x => -1 * cubeChi n S x * g x) T|) =
      ∑ T, |boolFourierCoeff n g T| :=
  (walsh_multiplication_isometries (fun x => -1 * cubeChi n S x)).2.mpr
    ⟨S,-1,by norm_num,rfl⟩ g
