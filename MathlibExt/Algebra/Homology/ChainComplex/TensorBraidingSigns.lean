/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalComplexSymmetryDownNat

/-!
# Bilinear and shifted laws for the existing native Nat symmetry sign

The sign and its native typeclasses are the already-published Nat total
symmetry construction. These additive and shifted identities are the
coefficient laws needed by mixed B compatibility and the two hexagons.
-/

@[expose] public section

namespace ChainComplex

local notation "κ" => ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)

theorem tensorSwapSign_add_left (p p' q : ℕ) : κ (p + p') q = κ p q * κ p' q := by
  simp only [HomologicalComplex.ComplexShape.σ_down_ℕ, Nat.add_mul, pow_add]

theorem tensorSwapSign_add_right (p q q' : ℕ) : κ p (q + q') = κ p q * κ p q' := by
  simp only [HomologicalComplex.ComplexShape.σ_down_ℕ, Nat.mul_add, pow_add]

theorem tensorSwapSign_succ_left (p q : ℕ) : κ (p + 1) q = κ p q * (-1 : ℤˣ) ^ q := by
  simp only [HomologicalComplex.ComplexShape.σ_down_ℕ, Nat.add_mul, Nat.one_mul, pow_add]

theorem tensorSwapSign_succ_right (p q : ℕ) : κ p (q + 1) = κ p q * (-1 : ℤˣ) ^ p := by
  simp only [HomologicalComplex.ComplexShape.σ_down_ℕ, Nat.mul_add, Nat.mul_one, pow_add]

end ChainComplex
