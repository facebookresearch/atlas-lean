/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetAPZero

/-!
# Witnesses and lower bounds for restricted signed sumsets

An injectively indexed finite set admits a membership certificate given by its indexed
coefficients in $\{-1,0,1\}$ with a prescribed sum of absolute values. A list of distinct
positive members gives at least twice its length in the sumset by negation.

## References

* The indexed certificate and count by sign parallel `mem_four_of_indexed_coefficients` and
  `card_ge_of_positive_sums` in
  `MathlibExt/Combinatorics/Additive/RestrictedSignedSumsetFourUnequalOuterGaps.lean`
  (https://github.com/facebookresearch/atlas-lean/pull/13832). Both results here allow arbitrary
  sum lengths, and the count uses `signed_neg` from `RestrictedSignedSumsetAPZero`.
-/

namespace MetaMathlibExt

/-- **Restricted signed membership from indexed coefficients.** For an injective integer sequence
$a$ indexed by `Fin n`, coefficients in $\{-1,0,1\}$ with sum of absolute values $h$
produce an element of the restricted signed $h$-fold sumset of the values of $a$. -/
public theorem mem_restrictedSignedSumset_of_fin_coefficients {n h : ℕ} {a : Fin n → ℤ}
    (ha : Function.Injective a) (c : Fin n → ℤ) (hc : ∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1)
    (hcount : ∑ i, |c i| = (h : ℤ)) :
    (∑ i, c i * a i) ∈ restrictedSignedSumset h (orderedFinset a) := by
  classical
  let w := Function.extend a c 0
  have hw (i : Fin n) : w (a i) = c i := ha.extend_apply _ _ i
  refine (mem_restrictedSignedSumset_iff _ _ _).mpr ⟨w, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    simpa only [hw] using hc i
  · rw [orderedFinset, Finset.sum_image ha.injOn]
    simpa only [hw] using hcount
  · rw [orderedFinset, Finset.sum_image ha.injOn]
    simp only [hw]

/-- **Counting positive restricted signed sums.** If a list has no duplicates and all of its
entries are positive members of the restricted signed $h$-fold sumset of a finite integer set $A$,
then that sumset has at least twice the length of the list in elements. -/
public theorem card_restrictedSignedSumset_ge_twice_length {h : ℕ} {A : Finset ℤ} {xs : List ℤ}
    (hd : xs.Nodup) (hp : ∀ x ∈ xs, 0 < x) (hm : ∀ x ∈ xs, x ∈ restrictedSignedSumset h A) :
    2 * xs.length ≤ (restrictedSignedSumset h A).card := by
  have hboth : (xs ++ xs.map Neg.neg).Nodup := by
    refine List.nodup_append.mpr ⟨hd, hd.map neg_injective, ?_⟩
    intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have hxpos := hp x hx
    have hzpos := hp z hz
    omega
  have hsub : (xs ++ xs.map Neg.neg).toFinset ⊆ restrictedSignedSumset h A := by
    intro x hx
    rcases List.mem_append.mp (List.mem_toFinset.mp hx) with hpos | hneg
    · exact hm x hpos
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hneg
      exact signed_neg (hm z hz)
  have hn := Finset.card_le_card hsub
  simpa only [List.toFinset_card_of_nodup hboth, List.length_append, List.length_map, two_mul]
    using hn

end MetaMathlibExt
