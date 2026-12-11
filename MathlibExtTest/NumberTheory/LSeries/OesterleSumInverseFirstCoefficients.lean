/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleSumInverseFirstCoefficients

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleSumInverseFirstCoefficients`. -/

namespace OesterleSumInverseFirstCoefficientsTest

#check @MetaMathlibExt.OesterleFundamentalIdentity.sum_inv_reducedForms_first_le

open MetaMathlibExt in
/-- A prime dividing `D` is exactly a prime where the Kronecker symbol vanishes. -/
example {D : ℤ} {p : ℕ} (hp : p.Prime) (hpD : (p : ℤ) ∣ D) : kroneckerSym D p = 0 :=
  (kroneckerSym_prime_cases hp).1.2 hpD

end OesterleSumInverseFirstCoefficientsTest
