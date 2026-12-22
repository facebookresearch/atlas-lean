/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DiagonalCubicPeriodFieldsOfConductorNinetyOne

open MetaMathlibExt NumberField Polynomial

example : Irreducible (X ^ 3 - X ^ 2 - 30 * X + 64 : ℚ[X]) ∧
    Irreducible (X ^ 3 - X ^ 2 - 30 * X - 27 : ℚ[X]) := by
  have plus := (diagonal_cubic_period_indices_and_prime_decomposition true).1
  have minus := (diagonal_cubic_period_indices_and_prime_decomposition false).1
  change _ = X ^ 3 - X ^ 2 - 30 * X + 64 at plus
  change _ = X ^ 3 - X ^ 2 - 30 * X - 27 at minus
  rw [← plus, ← minus]
  exact ⟨minpoly.irreducible (RingOfIntegers.isIntegral_coe _).tower_top,
    minpoly.irreducible (RingOfIntegers.isIntegral_coe _).tower_top⟩
