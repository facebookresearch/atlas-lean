/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Algebra.Polynomial.Splits

/-!
# An annihilating polynomial from the distinct eigenvalues

When the characteristic polynomial splits, every eigenvalue contributes at least one root to its
degree. Reserving one root for each of the other eigenvalues bounds the multiplicity of any one
of them, without computing the individual multiplicities.

## Main results

* `Module.End.aeval_pow_prod_distinct_roots_eq_zero`: a uniform exponent for the product of the
  distinct eigenvalue factors, depending only on the dimension and the number of eigenvalues.
-/

public section

open Polynomial

namespace Module.End

/-- **An annihilator from the distinct eigenvalues.** Let $T$ act on an $n$-dimensional vector
space over a field, and suppose its characteristic polynomial splits. Let $S$ be the set of its
$k$ distinct eigenvalues and let $q(X)=\prod_{a\in S}(X-a)$. Then $q(T)^{n+1-k}=0$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5B, Exercise 24, p. 153](https://linear.axler.net/LADR4e.pdf#page=167), for an operator on a
finite-dimensional complex vector space whose eigenvalues are $5$ and $6$. The uniform bound for
any split characteristic polynomial and any number of distinct eigenvalues is derived here. -/
theorem aeval_pow_prod_distinct_roots_eq_zero {K V : Type*} [Field K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : End K V) (hs : T.charpoly.Splits) :
    aeval T ((∏ a ∈ T.charpoly.roots.toFinset, (X - C a)) ^
      (finrank K V + 1 - T.charpoly.roots.toFinset.card)) = 0 := by
  let r := T.charpoly.roots
  let q := ∏ a ∈ r.toFinset, (X - C a)
  have hq : q ≠ 0 := (monic_prod_X_sub_C id r.toFinset).ne_zero
  apply aeval_eq_zero_of_dvd_aeval_eq_zero (p := T.charpoly) _ (LinearMap.aeval_self_charpoly T)
  apply (hs.dvd_iff_roots_le_roots T.charpoly_monic.ne_zero (pow_ne_zero _ hq)).mpr
  rw [roots_pow, roots_prod_X_sub_C]
  change r ≤ (finrank K V + 1 - r.toFinset.card) • r.toFinset.val
  have hn : r.card = finrank K V := hs.natDegree_eq_card_roots.symm.trans T.charpoly_natDegree
  apply Multiset.le_iff_count.mpr
  intro a
  rw [Multiset.count_nsmul, Multiset.toFinset_val, Multiset.count_dedup]
  by_cases ha : a ∈ r
  · rw [ite_eq_left ha, mul_one, Multiset.card_toFinset]
    have h := Multiset.count_le_card a (r - r.dedup)
    rw [Multiset.count_sub, Multiset.count_dedup, ite_eq_left ha, Multiset.card_sub r.dedup_le] at h
    have := Multiset.card_le_card r.dedup_le
    omega
  · simp [ha]

end Module.End
