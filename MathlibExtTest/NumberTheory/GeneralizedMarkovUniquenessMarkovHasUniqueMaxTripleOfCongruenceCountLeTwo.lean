/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMarkovHasUniqueMaxTripleOfCongruenceCountLeTwo

/-!
# Tests for the classical Markov uniqueness criterion

Apply the criterion to the odd Markov number `5` and the even Markov number `34`,
using the triples `(1, 5, 2)` and `(1, 34, 13)` and their congruence root counts.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.2 (citing Aigner,
Corollary 3.17).
-/

namespace MathlibExtTest.NumberTheory

namespace GeneralizedMarkovUniquenessMarkovHasUniqueMaxTripleOfCongruenceCountLeTwo

open MetaMathlibExt

example : HasUniqueMaxGenMarkovTriple 0 5 := by
  exact markov_hasUniqueMaxTriple_of_congruenceCount_le_two
    ⟨1, 2, by unfold IsGenMarkovTriple; decide⟩ (by decide) (by decide)
    (le_of_eq genMarkovCongruenceCount_zero_five)

example : HasUniqueMaxGenMarkovTriple 0 34 := by
  exact markov_hasUniqueMaxTriple_of_congruenceCount_le_two
    ⟨1, 13, by unfold IsGenMarkovTriple; decide⟩ (by decide) (by decide) (by decide)

end GeneralizedMarkovUniquenessMarkovHasUniqueMaxTripleOfCongruenceCountLeTwo

end MathlibExtTest.NumberTheory
