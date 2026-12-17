/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.Rat
import MathlibExt.LinearAlgebra.FiniteDimensional.RankNullity

open Module LinearMap

-- Consumer with the original binders.
example {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [FiniteDimensional K V] (T : V →ₗ[K] W) :
    finrank K V = finrank K (ker T) + finrank K (range T) :=
  (finiteDimensional_range_and_finrank_eq_finrank_ker_add_finrank_range T).2

-- The range is finite-dimensional even when the codomain is not: a map into `ℕ → ℚ`.
example (T : (Fin 3 → ℚ) →ₗ[ℚ] (ℕ → ℚ)) : FiniteDimensional ℚ (range T) :=
  (finiteDimensional_range_and_finrank_eq_finrank_ker_add_finrank_range T).1

-- Over `ℚ`, a field other than `ℝ` and `ℂ`: a map from `ℚ³` with trivial kernel has a range of
-- dimension three.
example (T : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ)) (h : ker T = ⊥) : finrank ℚ (range T) = 3 := by
  have := (finiteDimensional_range_and_finrank_eq_finrank_ker_add_finrank_range T).2
  rw [h, finrank_bot, Module.finrank_fin_fun] at this
  omega
