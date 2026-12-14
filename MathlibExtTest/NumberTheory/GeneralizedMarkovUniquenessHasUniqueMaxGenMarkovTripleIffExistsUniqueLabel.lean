/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedMarkovCongruence
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleIffExistsUniqueLabel
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleOfCongruenceCountLeTwo
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMulEMul

/-!
# Tests for unique maximal triple via the fraction labeling

On the non-degenerate instance `k = 0`, `b = 5`, both directions of
`hasUniqueMaxGenMarkovTriple_iff_existsUnique_label` are exercised: uniqueness
of the maximal triple (via the congruence count) yields the unique fraction
label, and feeding that label back through the reverse direction recovers
uniqueness.
-/

namespace MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleIffExistsUniqueLabel

open MetaMathlibExt

theorem test_isGenMarkovNumber_zero_five : IsGenMarkovNumber 0 5 :=
  ⟨1, 2, by decide, by decide, by decide, by decide⟩

theorem test_hasUniqueMax_zero_five : HasUniqueMaxGenMarkovTriple 0 5 :=
  hasUniqueMaxGenMarkovTriple_of_congruenceCount_le_two
    test_isGenMarkovNumber_zero_five (by decide) (by decide)
    genMarkovCongruenceCount_zero_five.le

theorem test_existsUnique_label_zero_five :
    ∃! q : ℕ × ℕ, q.1 ≤ q.2 ∧ IsGenMarkovLabel 0 q 5 :=
  (hasUniqueMaxGenMarkovTriple_iff_existsUnique_label
    test_isGenMarkovNumber_zero_five).mp test_hasUniqueMax_zero_five

theorem test_roundtrip_hasUniqueMax_zero_five :
    HasUniqueMaxGenMarkovTriple 0 5 :=
  (hasUniqueMaxGenMarkovTriple_iff_existsUnique_label
    test_isGenMarkovNumber_zero_five).mpr test_existsUnique_label_zero_five

end MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleIffExistsUniqueLabel
