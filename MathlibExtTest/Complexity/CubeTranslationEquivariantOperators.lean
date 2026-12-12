/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeTranslationEquivariantOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (L : (BoolCube n → ℝ) →ₗ[ℝ] (BoolCube n → ℝ)) (h k : BoolCube n → ℝ)
    (comm : ∀ z f,L (fun x => f (cubeMul x z))=fun x => L f (cubeMul x z))
    (a : ∀ f,L f=boolConv f h) (b : ∀ f,L f=boolConv f k) : h=k := by
  exact ((cube_translation_equivariant_operators L).1.mp comm).unique a b
