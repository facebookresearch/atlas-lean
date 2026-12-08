/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.TotalComplexSymmetry

/-!
# Involutivity of the integer cochain total-complex symmetry

For integer cochain degrees, the total-complex interchange sign is
`(-1)^(p*q)`. Commutativity of integer multiplication makes exchanging the
two degrees twice preserve the sign. The instance makes the corresponding
tensor-complex involution available outside individual clients.
-/

@[expose] public section

namespace HomologicalComplex

instance totalComplexShapeSymmetrySymmetryUpInt :
    TotalComplexShapeSymmetrySymmetry (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) where
  σ_symm i j := by
    change (j * i).negOnePow = (i * j).negOnePow
    exact congrArg Int.negOnePow (mul_comm j i)

end HomologicalComplex
