/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BalancedBlockWalshComposition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {m n : ℕ} (f : BoolCube m → ℝ) (g : Fin m → BoolCube n → Bool)
    (bal : ∀ i,(𝔼 x,cubeVal (g i x))=0) :
    (𝔼 x : Fin m → BoolCube n,f (fun i => g i (x i)))=boolFourierCoeff m f ∅ := by
  simpa using ((balanced_block_walsh_composition f g bal) (fun _ => ∅)).1
