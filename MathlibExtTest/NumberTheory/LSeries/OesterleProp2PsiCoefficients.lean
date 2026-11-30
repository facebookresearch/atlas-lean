/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleProp2PsiCoefficients

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleProp2PsiCoefficients`. -/

open MetaMathlibExt

namespace OesterleProp2PsiCoefficientsTest

#check @norm_convolution_liouville_le_sqrt_mul_zetaTwoSqCoeffs

-- At `n = 1` the bound reads `|a 1| ≤ z 1`.
example {N : ℕ} {a : ℕ → ℂ} (ha1 : a 1 = 1)
    (hmul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hgood : ∀ p k : ℕ, p.Prime → ¬ p ∣ N →
      a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - p * a (p ^ k))
    (hbad : ∀ p k : ℕ, p.Prime → p ∣ N → a (p ^ (k + 2)) = a p * a (p ^ (k + 1)))
    (hreal : ∀ p : ℕ, p.Prime → (starRingEnd ℂ) (a p) = a p)
    (hRP : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ‖a p‖ ≤ 2 * √(p : ℝ))
    (hbadle : ∀ p : ℕ, p.Prime → p ∣ N → ‖a p‖ ≤ 1) :
    ‖(LSeries.convolution a fun n => (-1) ^ ArithmeticFunction.cardFactors n * a n) 1‖ ≤
      √((1 : ℕ) : ℝ) * zetaTwoSqCoeffs 1 :=
  norm_convolution_liouville_le_sqrt_mul_zetaTwoSqCoeffs ha1 hmul hgood hbad hreal hRP hbadle
    one_ne_zero

end OesterleProp2PsiCoefficientsTest
