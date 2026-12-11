/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqC4SqIntegerGroupDeterminantsFourFactorMembers
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for four-factor integer group determinants of `C₄ × C₄`

The instance `k = 1`, `l = m = n = 2` exercises all four conclusions with the primes
29 and 37 and four distinct products.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 21 (arXiv:2211.01597).
-/

namespace MathlibExtTest.Algebra.IntegerGroupDeterminantsC4SqC4SqIntegerGroupDeterminantsFourFactorMembers

open MetaMathlibExt

example :
    (404521 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) ∧
      (658489 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) ∧
      (512169 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) ∧
      (833721 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
  have h29 : (29 : ℤ) ∈ primesFiveModEight :=
    ⟨by norm_num, Int.prime_iff_natAbs_prime.2 (by decide), by norm_num⟩
  have h37 : (37 : ℤ) ∈ primesFiveModEight :=
    ⟨by norm_num, Int.prime_iff_natAbs_prime.2 (by decide), by norm_num⟩
  simpa using c4Sq_integerGroupDeterminants_four_factor_members 1 2 2 2
    h29 h37 h29 h37 h29 h37

end MathlibExtTest.Algebra.IntegerGroupDeterminantsC4SqC4SqIntegerGroupDeterminantsFourFactorMembers
