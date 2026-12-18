/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessGenCohnTreeNegSndEq

/-!
# Tests for the negative-parameter Cohn matrix shape

The characteristic numbers are recovered from the theorem on a classical left continuation
and a positive-parameter right continuation, both with middle Farey fraction in $(0,1)$. A
further example applies the positivity of the upper-left entry for $k = 2$.

## References

* Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
  Are Prime Powers*, INTEGERS 26 (2026), Article A91, Lemmas 4.4 and 4.5.
-/

namespace MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessGenCohnTreeNegSndEq

open MetaMathlibExt

example : IsGenMarkovCharNumber 1 13 5 5 := by
  obtain ⟨u, hc, hu, _, _⟩ := genCohnTree_neg_snd_eq 0 [false, false]
    (by decide) (by decide)
  have he : (genCohnTree 0 0 [false, false]).2.1 0 0 = (5 : ℤ) := by decide
  have hu' : u = 5 := Int.natCast_inj.mp (hu.symm.trans he)
  subst u
  have ht : genMarkovTree 0 [false, false] = (1, 13, 5) := by decide
  simpa only [ht] using hc

example : IsGenMarkovCharNumber 13 217 3 67 := by
  obtain ⟨u, hc, hu, _, _⟩ := genCohnTree_neg_snd_eq 1 [false, true]
    (by decide) (by decide)
  have he : (genCohnTree 1 (-1) [false, true]).2.1 0 0 = (67 : ℤ) := by decide
  have hu' : u = 67 := Int.natCast_inj.mp (hu.symm.trans he)
  subst u
  have ht : genMarkovTree 1 [false, true] = (13, 217, 3) := by decide
  simpa only [ht] using hc

example : 0 < (genCohnTree 2 (-2) [false, true, false]).2.1 0 0 :=
  genCohnTree_neg_snd_entry_pos 2 [false, true, false] (by decide) (by decide)

#print axioms genCohnTree_neg_snd_entry_pos

end MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessGenCohnTreeNegSndEq
