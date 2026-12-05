/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleOneSplitPrime

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleOneSplitPrime`. -/

namespace OesterleOneSplitPrimeTest

#check @MetaMathlibExt.OesterleFundamentalIdentity.eq_of_kroneckerSym_eq_one_of_le_oesterleU

open MetaMathlibExt MetaMathlibExt.OesterleFundamentalIdentity in
/-- The theorem applies with its intended signature, and a prime equal to `U` is allowed: the
bound on `p` is `p ≤ U`, not `p < U`. -/
example {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D)
    (hd : 4 < D.natAbs)
    (hB : ∀ n : ℕ, (n : ℝ) ≤ √(D.natAbs : ℝ) / 2 →
      reducedFormsCoeffs (reducedFormsOfDiscriminant D) n = (AbsMoebiusKronecker.nu D n : ℝ))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpU : (p : ℝ) = oesterleU D.natAbs (gaussClassNumber D))
    (hqU : (q : ℝ) ≤ oesterleU D.natAbs (gaussClassNumber D))
    (hχp : kroneckerSym D p = 1) (hχq : kroneckerSym D q = 1) : p = q :=
  eq_of_kroneckerSym_eq_one_of_le_oesterleU hD hd hB hp hq hpU.le hqU hχp hχq

end OesterleOneSplitPrimeTest
