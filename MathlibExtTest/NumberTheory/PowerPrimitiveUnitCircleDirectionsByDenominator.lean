/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PowerPrimitiveUnitCircleDirectionsByDenominator

open MetaMathlibExt

example :
    let T (z : ℂ) := Complex.normSq z = 1 ∧
      ∃ n : ℕ, 0 < n ∧ ∃ a : GaussianInt, (n : ℂ) * z = GaussianInt.toComplex a
    let H (z : ℂ) :=
      sInf {n : ℕ | 0 < n ∧ ∃ a : GaussianInt, (n : ℂ) * z = GaussianInt.toComplex a}
    let squares (d : ℕ) := Nat.card {z : ℂ // T z ∧ H z = d ∧ ∃ y : ℂ, T y ∧ y ^ 2 = z}
    squares 25 = 4 ∧ squares 5 = 0 := by
  intro T H squares
  have at25 := rational_unit_circle_power_fibers.2.2.2.1 25 2 (by decide) (by decide)
  have at5 := rational_unit_circle_power_fibers.2.2.2.1 5 2 (by decide) (by decide)
  exact ⟨at25.trans (by decide +kernel), at5.trans (by decide +kernel)⟩
