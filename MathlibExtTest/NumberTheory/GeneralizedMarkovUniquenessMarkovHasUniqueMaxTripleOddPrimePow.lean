/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMarkovHasUniqueMaxTripleOddPrimePow

import MathlibExt.NumberTheory.GeneralizedMarkovTreeComputation

/-!
# Tests for uniqueness of odd prime power Markov numbers

The tests determine the endpoints for maxima $5$, $169=13^2$, and $34=2\cdot17$,
and derive endpoint uniqueness for twice odd prime powers with exponent at least two.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.3 (citing Aigner,
Corollary 3.20).
-/

namespace MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessMarkovHasUniqueMaxTripleOddPrimePow

open MetaMathlibExt

private theorem endpoints {b a c r s : ℕ} (hu : HasUniqueMaxGenMarkovTriple 0 b)
    (ht : IsGenMarkovTriple 0 a b c) (hab : a ≤ b) (hcb : c ≤ b)
    (hr : IsGenMarkovTriple 0 r b s) (hrb : r ≤ b) (hsb : s ≤ b) :
    (a = r ∧ c = s) ∨ (a = s ∧ c = r) := by
  obtain ⟨u, v, _, _, _, h⟩ := hu
  have hknown := h r s hr hrb hsb
  have hnew := h a c ht hab hcb
  rcases hknown with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hnew
  · exact hnew.elim Or.inr Or.inl

example {a c : ℕ} (ht : IsGenMarkovTriple 0 a 5 c) (ha : a ≤ 5) (hc : c ≤ 5) :
    (a = 1 ∧ c = 2) ∨ (a = 2 ∧ c = 1) := by
  have hu := markov_hasUniqueMaxTriple_odd_prime_pow (b := 5) (p := 5) (m := 1)
    ⟨1, 2, isGenMarkovTriple_iff.mpr (by decide)⟩ (by decide) (by decide) (by decide)
    (Or.inl (by decide))
  exact endpoints hu ht ha hc (isGenMarkovTriple_iff.mpr (by decide))
    (by decide) (by decide)

example {a c : ℕ} (ht : IsGenMarkovTriple 0 a 169 c) (ha : a ≤ 169) (hc : c ≤ 169) :
    (a = 2 ∧ c = 29) ∨ (a = 29 ∧ c = 2) := by
  have hu := markov_hasUniqueMaxTriple_odd_prime_pow (b := 169) (p := 13) (m := 2)
    ⟨2, 29, isGenMarkovTriple_iff.mpr (by decide)⟩ (by decide) (by decide) (by decide)
    (Or.inl (by decide))
  exact endpoints hu ht ha hc (isGenMarkovTriple_iff.mpr (by decide))
    (by decide) (by decide)

example {a c : ℕ} (ht : IsGenMarkovTriple 0 a 34 c) (ha : a ≤ 34) (hc : c ≤ 34) :
    (a = 1 ∧ c = 13) ∨ (a = 13 ∧ c = 1) := by
  have hu := markov_hasUniqueMaxTriple_odd_prime_pow (b := 34) (p := 17) (m := 1)
    ⟨1, 13, isGenMarkovTriple_iff.mpr (by decide)⟩ (by decide) (by decide) (by decide)
    (Or.inr (by decide))
  exact endpoints hu ht ha hc (isGenMarkovTriple_iff.mpr (by decide))
    (by decide) (by decide)

example {p m a c r s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 2 ≤ m)
    (ht : IsGenMarkovTriple 0 a (2 * p ^ m) c) (ha : a ≤ 2 * p ^ m) (hc : c ≤ 2 * p ^ m)
    (hr : IsGenMarkovTriple 0 r (2 * p ^ m) s) (hrb : r ≤ 2 * p ^ m) (hsb : s ≤ 2 * p ^ m) :
    (a = r ∧ c = s) ∨ (a = s ∧ c = r) := by
  have hu := markov_hasUniqueMaxTriple_odd_prime_pow ⟨a, c, ht⟩ hp hp2
    (Nat.le_trans (by decide) hm) (Or.inr rfl)
  exact endpoints hu ht ha hc hr hrb hsb

end MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessMarkovHasUniqueMaxTripleOddPrimePow
