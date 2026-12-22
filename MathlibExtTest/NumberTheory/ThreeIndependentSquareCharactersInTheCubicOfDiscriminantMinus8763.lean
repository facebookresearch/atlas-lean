/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeIndependentSquareCharactersInTheCubicOfDiscriminantMinus8763

open Polynomial MetaMathlibExt

example : Irreducible (X ^ 3 + X ^ 2 + 5 * X - 16 : ℚ[X]) :=
  three_square_characters_of_the_cubic_of_discriminant_minus8763.choose

example :
    let f : ℚ[X] := X ^ 3 + X ^ 2 + 5 * X - 16
    ¬IsSquare (AdjoinRoot.root f) := by
  obtain ⟨_, h, _⟩ := three_square_characters_of_the_cubic_of_discriminant_minus8763
  simpa using h (![0, 1, 0] : Fin 3 → Fin 2) (by decide)
