/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/Algebra/Homology/ComplexShapeSigns.lean` (Mathlib):
https://github.com/leanprover-community/mathlib4
Revision: fc4f59e577feb1a4956671bc04ac18aaaf8cd842
Copyright (c) 2023 Joël Riou. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Joël Riou
-/

module

public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import MathlibExt.Algebra.Homology.TensorSignsDownInt

/-!
# Signed total-complex symmetry for integer chain complexes

The standard tensor signs on `down ℤ` admit the canonical signed swap
`σ(p,q) = (p*q).negOnePow`. Both differential-sign identities follow
from the actual predecessor relation and the square of a sign being one.
Swapping twice retains this same sign because integer multiplication is
commutative.
-/

@[expose] public section

namespace ComplexShape

instance totalComplexShapeSymmetryDownInt :
    TotalComplexShapeSymmetry (down ℤ) (down ℤ) (down ℤ) where
  symm p q := add_comm q p
  σ p q := (p * q).negOnePow
  σ_ε₁ := by
    rintro p p' hp q
    change p' + 1 = p at hp
    subst p
    change ((p' + 1) * q).negOnePow * 1 =
      q.negOnePow * (p' * q).negOnePow
    rw [mul_one, add_mul, one_mul, Int.negOnePow_add]
    exact mul_comm _ _
  σ_ε₂ := by
    rintro p q q' hq
    change q' + 1 = q at hq
    subst q
    change (p * (q' + 1)).negOnePow * p.negOnePow =
      1 * (p * q').negOnePow
    rw [one_mul, mul_add, mul_one, Int.negOnePow_add, mul_assoc,
      Int.units_mul_self, mul_one]

/-- The actual canonical swap coefficient for any two integer degrees. -/
@[simp]
theorem σ_down_ℤ (p q : ℤ) : σ (down ℤ) (down ℤ) (down ℤ) p q =
    (p * q).negOnePow := rfl

instance totalComplexShapeSymmetrySymmetryDownInt :
    TotalComplexShapeSymmetrySymmetry (down ℤ) (down ℤ) (down ℤ) where
  σ_symm p q := by
    rw [σ_down_ℤ, σ_down_ℤ, Int.mul_comm q p]

end ComplexShape
