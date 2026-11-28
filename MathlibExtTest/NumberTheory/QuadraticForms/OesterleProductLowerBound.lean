/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.OesterleProductLowerBound

/-!
# Tests for the lower bound for Oesterlé's product
-/

set_option autoImplicit false

@[expose] public section

namespace OesterleProductLowerBoundTest

open MetaMathlibExt

/-- $-15$ is a fundamental discriminant. -/
theorem isFundamental_neg_fifteen :
    ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-15) := by
  refine ⟨by norm_num, Or.inl ⟨?_, by norm_num⟩⟩
  rw [← Int.squarefree_natAbs, show (-15 : ℤ).natAbs = 3 * 5 by rfl]
  exact Nat.squarefree_mul_iff.2 ⟨by norm_num, Nat.prime_three.squarefree,
    Nat.prime_five.squarefree⟩

/-- For $D = -15$ the product runs over $P(15) = \{3\}$. -/
example : (1 / 6 : ℝ) * (1 / 2) ^ padicValNat 2 (gaussClassNumber (-15)) ≤
    ∏ p ∈ ({3} : Finset ℕ), (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) := by
  have h := oesterle_product_lower_bound isFundamental_neg_fifteen
  have hP : (-15 : ℤ).natAbs.primeFactors.erase ((-15 : ℤ).natAbs.primeFactors.sup id) = {3} := by
    rw [show (-15 : ℤ).natAbs = 3 * 5 by rfl,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
    decide
  rwa [hP] at h

#check @oesterle_product_lower_bound

end OesterleProductLowerBoundTest
