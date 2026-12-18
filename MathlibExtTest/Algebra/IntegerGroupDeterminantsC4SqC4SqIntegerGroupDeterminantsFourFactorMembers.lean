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
29 and 37 and four distinct products. Theorem 1 then places `1625` and `2^16 · 3` in the set
and excludes `2`.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 21 and Theorem 1 (arXiv:2211.01597).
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

-- `1625 = 5 · 5 · 5 · 13` lies in the exceptional set `A`.
example : (1625 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
  rw [integerGroupDeterminants_c4Sq.2]
  exact Or.inr mem_c4SqExceptionalSet_1625

example : (2 ^ 16 * 3 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
  rw [integerGroupDeterminants_c4Sq.2]
  exact Or.inl (Or.inr ⟨3, rfl⟩)

example : (2 : ℤ) ∉ integerGroupDeterminants (Fin 4 × Fin 4) := by
  rw [integerGroupDeterminants_c4Sq.2]
  rintro (((⟨m, h⟩ | ⟨p, -, m, h⟩) | ⟨m, h⟩) | h)
  · omega
  · have h2 : (2 : ℤ) ^ 15 ∣ 2 ^ 15 * p * (2 * m + 1) := ⟨p * (2 * m + 1), by ring⟩
    rw [← h] at h2
    norm_num at h2
  · norm_num at h
    omega
  · obtain ⟨m, hm⟩ := integerGroupDeterminants_c4Sq.1.1 h
    omega

end MathlibExtTest.Algebra.IntegerGroupDeterminantsC4SqC4SqIntegerGroupDeterminantsFourFactorMembers
