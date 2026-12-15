/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DiagonalEuclideanMinimum
import Mathlib.Data.Fintype.Fin

open MathlibExt.NumberTheory

example : ¬∀ x : Fin 4 → ℚ, ∃ z : Fin 4 → ℤ, ∑ i, (x i - z i) ^ 2 < 1 := by
  simpa using mt (diagonal_euclidean_minimum (fun _ : Fin 4 ↦ 1)).2.mp (by decide)

#print axioms diagonal_euclidean_minimum
