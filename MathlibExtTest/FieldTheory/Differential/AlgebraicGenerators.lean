/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Differential.AlgebraicGenerators

example {L : Type*} [Field L] [CharZero L] (x y : L) (D E : Derivation ℚ L L)
    (h : D x = E x) (hy : IsAlgebraic (IntermediateField.adjoin ℚ {x}) y) : D y = E y := by
  apply D.eq_on_separable_over_adjoin E (S := {x})
  · simpa using h
  · exact PerfectField.separable_of_irreducible (minpoly.irreducible hy.isIntegral)
