/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleOfCongruenceCountLeTwo
import Mathlib.Tactic.NormNum

/-!
# Tests for uniqueness from the generalized Markov congruence

Classical maximum `5` and generalized maximum `13` test the criterion using
witnesses with larger endpoints. Exact congruence counts and endpoint recovery
exercise the count hypothesis and both possible endpoint orders.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.5.
-/

namespace MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleOfCongruenceCountLeTwo

open MetaMathlibExt

private theorem thirteen_count : genMarkovCongruenceCount 1 13 = 2 := by decide

private theorem five_unique : HasUniqueMaxGenMarkovTriple 0 5 := by
  apply hasUniqueMaxGenMarkovTriple_of_congruenceCount_le_two
    (show IsGenMarkovNumber 0 5 from ⟨2, 29, by norm_num [IsGenMarkovTriple]⟩)
    (by decide) (by decide)
  exact le_of_eq genMarkovCongruenceCount_zero_five

private theorem thirteen_unique : HasUniqueMaxGenMarkovTriple 1 13 := by
  apply hasUniqueMaxGenMarkovTriple_of_congruenceCount_le_two
    (show IsGenMarkovNumber 1 13 from ⟨3, 217, by norm_num [IsGenMarkovTriple]⟩)
    (by decide) (by decide)
  exact le_of_eq thirteen_count

private theorem five_endpoints (a c : ℕ) (ht : IsGenMarkovTriple 0 a 5 c)
    (ha : a ≤ 5) (hc : c ≤ 5) : (a = 1 ∧ c = 2) ∨ (a = 2 ∧ c = 1) := by
  obtain ⟨u, v, _, _, _, huniq⟩ := five_unique
  have hbase := huniq 1 2 (by norm_num [IsGenMarkovTriple]) (by decide) (by decide)
  have hcand := huniq a c ht ha hc
  rcases hbase with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;>
    rcases hcand with ⟨ha', hc'⟩ | ⟨hc', ha'⟩ <;> omega

private theorem thirteen_endpoints (a c : ℕ) (ht : IsGenMarkovTriple 1 a 13 c)
    (ha : a ≤ 13) (hc : c ≤ 13) : (a = 1 ∧ c = 3) ∨ (a = 3 ∧ c = 1) := by
  obtain ⟨u, v, _, _, _, huniq⟩ := thirteen_unique
  have hbase := huniq 1 3 (by norm_num [IsGenMarkovTriple]) (by decide) (by decide)
  have hcand := huniq a c ht ha hc
  rcases hbase with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;>
    rcases hcand with ⟨ha', hc'⟩ | ⟨hc', ha'⟩ <;> omega

example (a c : ℕ) (ht : IsGenMarkovTriple 0 a 5 c) (ha : a ≤ 5) (hc : c ≤ 5) :
    (a = 1 ∧ c = 2) ∨ (a = 2 ∧ c = 1) := five_endpoints a c ht ha hc

example (a c : ℕ) (ht : IsGenMarkovTriple 1 a 13 c) (ha : a ≤ 13) (hc : c ≤ 13) :
    (a = 1 ∧ c = 3) ∨ (a = 3 ∧ c = 1) := thirteen_endpoints a c ht ha hc

end MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleOfCongruenceCountLeTwo
