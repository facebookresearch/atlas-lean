/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.IrreducibleElementsPolynomialUFD
import Mathlib.RingTheory.Int.Basic

/-!
# Tests for irreducible elements of the polynomial ring over a unique factorization domain

The constant `2` is irreducible in `ℤ[X]`, and `X` is irreducible in `ℤ[X]`, hence a nonconstant
primitive polynomial irreducible over `ℚ`.
-/

namespace MathlibExtTest.RingTheory.Polynomial.IrreducibleElementsPolynomialUFD

open MetaMathlibExt _root_.Polynomial

example : Irreducible (C 2 : ℤ[X]) :=
  (irreducible_iff_C_or_isPrimitive_irreducible_map ℚ _).mpr
    (Or.inl ⟨2, rfl, Prime.irreducible Int.prime_two⟩)

example : Irreducible ((X : ℤ[X]).map (algebraMap ℤ ℚ)) := by
  rcases (irreducible_iff_C_or_isPrimitive_irreducible_map ℚ (X : ℤ[X])).mp irreducible_X with
    ⟨c, hc, -⟩ | ⟨-, -, h⟩
  · have := congrArg natDegree hc
    simp at this
  · exact h

end MathlibExtTest.RingTheory.Polynomial.IrreducibleElementsPolynomialUFD
