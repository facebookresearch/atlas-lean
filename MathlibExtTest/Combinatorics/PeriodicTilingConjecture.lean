/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.PeriodicTilingConjecture

open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture
open MathlibExt.Combinatorics.PeriodicTiling

-- With `q = 4`, the last non-zero base-4 digit of `12 = 4 · 3` is `3`.
example : fq 2 12 = 3 := by
  rw [show (12 : ℤ) = 2 ^ 2 * 3 by norm_num, fq_mul_pow, fq_eq_cast_of_cast_ne_zero (by decide)]
  rfl

-- `fq` never vanishes once `q ≥ 2`, including at `0`.
example : fq 3 0 ≠ 0 := fq_ne_zero (by norm_num) 0

-- The standard Sudoku solution `F (n, m) = fq s₀ m` has good columns on every board width.
example : IsSudoku 2 16 (fun _ m => fq 2 m) ∧ HasGoodColumns 2 16 (fun _ m => fq 2 m) :=
  ⟨isSudoku_standard, hasGoodColumns_standard⟩

-- Periodicity along a vector is an expressible property of functions `ℤ × ℤ → ZMod 4`.
example : Expressible (fun α : ℤ × ℤ → ZMod 4 => ∀ x, α (x + (1, 0)) = α x) :=
  expressible_periodic (1, 0)

-- The three main results, as stated.
example : ∃ (G₀ : Type) (_ : AddCommGroup G₀) (_ : Finite G₀),
    ∃ F : Set (ℤ × ℤ × G₀), F.Finite ∧ F.Nonempty ∧ IsAperiodicTilingEquation F :=
  theorem_1_4

example : ∀ᶠ d in Filter.atTop, ∃ F : Set (Fin d → ℤ),
    F.Finite ∧ F.Nonempty ∧ IsAperiodicTilingEquation F :=
  corollary_1_6

example : ∀ᶠ d in Filter.atTop, ∃ σ : Set (Fin d → ℝ), Bornology.IsBounded σ ∧
    MeasurableSet σ ∧ 0 < MeasureTheory.volume σ ∧ IsAperiodicContinuousTilingEquation σ :=
  corollary_1_7
