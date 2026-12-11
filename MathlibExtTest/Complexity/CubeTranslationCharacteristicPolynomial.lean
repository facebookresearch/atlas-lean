/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeTranslationCharacteristicPolynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Matrix

example {n : ℕ} (h : BoolCube n → ℝ) (nz : ∀ S,boolFourierCoeff n h S≠0) :
    let K : Matrix (BoolCube n) (BoolCube n) ℝ := fun x y => h (cubeMul x y)/(2:ℝ)^n
    K.det≠0 := by
  intro K z; obtain ⟨S,e⟩ := (cube_translation_characteristic_polynomial h).2.2.mp z
  exact nz S e
