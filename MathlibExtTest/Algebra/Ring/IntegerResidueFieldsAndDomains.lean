/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Ring.IntegerResidueFieldsAndDomains
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for integer residue fields and domains

`ℤ/5ℤ` is a field, and `ℤ/6ℤ` is not an integral domain.
-/

namespace MathlibExtTest.Algebra.Ring.IntegerResidueFieldsAndDomains

open MetaMathlibExt

example : IsField (ℤ ⧸ Ideal.span {((5 : ℕ) : ℤ)}) :=
  (isField_quotient_iff_prime_and_isDomain_quotient_iff_prime.1 5 (by norm_num)).mpr
    (by norm_num)

example : ¬ IsDomain (ℤ ⧸ Ideal.span {((6 : ℕ) : ℤ)}) := by
  rw [isField_quotient_iff_prime_and_isDomain_quotient_iff_prime.2 6 (by norm_num)]
  norm_num

end MathlibExtTest.Algebra.Ring.IntegerResidueFieldsAndDomains
