/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice above covers ATLAS integration changes.
Original upstream code retains its original license notices below.
-/

/-
Material declarations and proofs are traced to the immutable upstream files in
provenance/open-conjectures.json. ATLAS adds notices and omits non-license source
prose; source declarations and proofs are unchanged. Historical source labels
below are retained from the source snapshot, not independently reverified.
-/

/-
Portions adapted from KitaKen1/oeis-a159829-conjecture1-counterexample.
Licensed under Apache-2.0; the complete original root license is retained in
OpenConjectures/LICENSES/oeis-a159829-counterexample.txt. Upstream names no copyright holder.
-/

/- Historical source status: mixed; source adequacy: source_faithful. -/

module

public import OpenConjectures.NumberTheory.OeisA159829.Statement
public import Mathlib.Tactic

@[expose] public section

namespace OpenConjectures.NumberTheory.OeisA159829


theorem conjecture1_odd_classification (k : ℕ) (hk : 3 ≤ k) (hkodd : Odd k) :
    {p : ℕ | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ p.Prime ∧ p = n ^ k + m ^ k} = {2} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, m, hn, hm, hp, rfl⟩
    have hdiv : n + m ∣ n ^ k + m ^ k := hkodd.nat_add_dvd_pow_add_pow n m
    rcases hp.eq_one_or_self_of_dvd (n + m) hdiv with hone | heq
    · omega
    · have hn_le : n ≤ 1 := by
        by_contra hnot
        have hn_gt : 1 < n := by omega
        have hnpow : n < n ^ k := by
          simpa only [pow_one] using Nat.pow_lt_pow_right hn_gt (by omega : 1 < k)
        have hmpow : m ≤ m ^ k := le_self_pow hm (by omega : k ≠ 0)
        have : n + m < n ^ k + m ^ k := Nat.add_lt_add_of_lt_of_le hnpow hmpow
        omega
      have hm_le : m ≤ 1 := by
        by_contra hnot
        have hm_gt : 1 < m := by omega
        have hmpow : m < m ^ k := by
          simpa only [pow_one] using Nat.pow_lt_pow_right hm_gt (by omega : 1 < k)
        have hnpow : n ≤ n ^ k := le_self_pow hn (by omega : k ≠ 0)
        have : n + m < n ^ k + m ^ k := Nat.add_lt_add_of_le_of_lt hnpow hmpow
        omega
      omega
  · rintro rfl
    exact ⟨1, 1, by simp, by simp, by decide, by simp⟩


theorem not_conjecture1 : ¬ conjecture1 := by
  intro h
  have hinf := h 3 (by decide)
  rw [conjecture1_odd_classification 3 (by decide) (by decide)] at hinf
  exact (Set.finite_singleton 2).not_infinite hinf

end OpenConjectures.NumberTheory.OeisA159829
