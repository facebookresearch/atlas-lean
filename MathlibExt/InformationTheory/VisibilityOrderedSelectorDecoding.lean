/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Visibility-ordered polynomial selector lists

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomial messages by evaluations. The faulty
unlabelled selector, ordered visibility guarantee and threshold obstruction are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.VisibilityOrderedSelectorDecoding
open Finset Polynomial

/-- **Witness keys for a branch not explainable by any earlier reference word.** A
received value need not identify its source. Count a key for index $i$ if the value
matches that polynomial but none of the polynomials at indices below $i$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan describes code symbols as polynomial evaluations. This
ordered visibility set for a selector row is defined here. -/
noncomputable def visible (S : Finset ℝ) (y : ℝ → ℝ) (p : ℕ → ℝ[X]) (i : ℕ) : Finset ℝ := by
  classical
  exact S.filter (fun x ↦ y x=(p i).eval x ∧ ∀ j < i, y x≠(p j).eval x)

/-- **Successive visibility forces every branch of any faulty polynomial selector fit.**
There are $m$ distinct degree-at-most-$d$ reference words in a specified order and
at most $m$ rival words of the same degree bound. Rivals must explain the observed
row outside $e$ bad keys. If branch $i$, numbered from zero, has strictly more than
$e+(m-i)d$ witnesses, the rival set is exactly the reference set. Rival labels need
not be observed and no rival visibility assumption is made. At four keys with two
lines and no faults, equality in the first threshold can allow disjoint competing
lists even when the second threshold holds strictly.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses polynomials for evaluation words. The ordered
list-recovery criterion and its equality-threshold counterexample are derived here. -/
theorem peel (S : Finset ℝ) (y : ℝ → ℝ) (p : ℕ → ℝ[X]) (m d e : ℕ) (Q : Finset ℝ[X])
    (sep : Set.InjOn p ↑(range m)) (trueDeg : ∀ i < m, (p i).natDegree ≤ d)
    (size : Q.card ≤ m) (rivalDeg : ∀ q ∈ Q, q.natDegree ≤ d)
    (count : ∀ i < m, e + (m - i) * d < (visible S y p i).card)
    (bad : Finset ℝ) (few : bad.card ≤ e) (fit : ∀ x ∈ S, x ∉ bad → ∃ q ∈ Q, q.eval x = y x) :
    (range m).image p=Q ∧
      (let sites : Finset ℝ := {0,1,2,3}; let v := fun x : ℝ ↦ if x<2 then (0:ℝ) else 1
       let P := fun i : ℕ ↦ if i=0 then (0:ℝ[X]) else 1
       (visible sites v P 0).card=2 ∧ (visible sites v P 1).card=2 ∧
         ∀ x∈sites,v x=x/2 ∨ v x=(x-1)/2) := by
  classical
  have includeAll i (hi : i<m) : p i∈Q := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      let T := visible S y p i; let done := (range i).image p
      have sub : done⊆Q := by
        intro q h; obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact ih j (mem_range.mp hj) ((mem_range.mp hj).trans hi)
      have ci : done.card=i := by
        rw [show done=(range i).image p from rfl,card_image_of_injOn,card_range]
        exact sep.mono (by intro j h; exact mem_range.mpr (lt_trans (mem_range.mp h) hi))
      by_contra out; let U := Q\done
      let keys := fun q : ℝ[X] ↦ T.filter (fun x ↦ (p i).eval x=q.eval x)
      have cover : T⊆bad∪U.biUnion keys := by
        intro x hx; by_cases b : x∈bad
        · exact mem_union_left _ b
        · have k := mem_filter.mp (show x∈S.filter _ from hx); obtain ⟨q,hq,eq⟩ := fit x k.1 b
          apply mem_union_right; apply mem_biUnion.mpr
          refine ⟨q,mem_sdiff.mpr ⟨hq,?_⟩,mem_filter.mpr ⟨hx,k.2.1.symm.trans eq.symm⟩⟩
          intro h; obtain ⟨j,hj,rfl⟩ := mem_image.mp h; exact (k.2.2 j (mem_range.mp hj)) eq.symm
      have each q (hq : q∈U) : (keys q).card≤d := by
        by_contra! large; have eq : p i=q := by
          apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun x : keys q ↦ (x:ℝ))
            Subtype.val_injective
          · intro x; exact (mem_filter.mp x.2).2
          · rw [Fintype.card_coe]
            exact lt_of_le_of_lt (max_le (trueDeg i hi) (rivalDeg _ (mem_sdiff.mp hq).1)) large
        exact out (eq ▸ (mem_sdiff.mp hq).1)
      have h1 := card_le_card cover; have h2 := card_union_le bad (U.biUnion keys)
      have h3 := card_biUnion_le (s:=U) (t:=keys); have h4 := sum_le_sum each
      simp only [sum_const,nsmul_eq_mul] at h4
      have h5 := card_sdiff_add_card_eq_card sub; change U.card+done.card=Q.card at h5
      have ub : U.card≤m-i := by omega
      have h6 := Nat.mul_le_mul_right d ub; have endLt := count i hi
      change e+(m-i)*d<T.card at endLt
      exact (not_le.mpr endLt) (h1.trans (h2.trans (Nat.add_le_add few (h3.trans (h4.trans h6)))))
  constructor
  · have sub : (range m).image p⊆Q := by
      intro q h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h; exact includeAll i (mem_range.mp hi)
    apply eq_of_subset_of_card_le sub; simpa only [card_image_of_injOn sep,card_range] using size
  · dsimp only; constructor
    · norm_num [visible,Finset.filter_insert,Finset.filter_singleton]
    constructor
    · norm_num [visible,Finset.filter_insert,Finset.filter_singleton,Nat.lt_one_iff]
    · intro x h; simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl <;> norm_num

end MathlibExt.InformationTheory.VisibilityOrderedSelectorDecoding
