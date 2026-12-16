/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.LinearAlgebra.OperatorRoots

open Module

-- Consumer with the original binders: a cube root of the identity plus a nilpotent operator on
-- a rational vector space of any dimension.
example {V : Type*} [AddCommGroup V] [Module ℚ V] {N : Module.End ℚ V} (hN : IsNilpotent N) :
    ∃ R : Module.End ℚ V, R ^ 3 = 1 + N :=
  Module.End.exists_pow_eq_one_add_of_isNilpotent hN (by norm_num)

-- Square roots of invertible operators on a finite-dimensional complex space (Axler 8.41).
example {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} (hT : IsUnit T) : ∃ R : Module.End ℂ V, R ^ 2 = T :=
  Module.End.exists_sq_eq_of_isUnit hT two_ne_zero

-- Edge case: the zero-dimensional space, with any `k ≠ 0` in the field.
example {T : Module.End ℂ (Fin 0 → ℂ)} (hT : IsUnit T) :
    ∃ R : Module.End ℂ (Fin 0 → ℂ), R ^ 5 = T :=
  Module.End.exists_pow_eq_of_isUnit hT (Nat.cast_ne_zero.mpr (by norm_num))
