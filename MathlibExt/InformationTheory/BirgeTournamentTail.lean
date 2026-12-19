/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace InformationTheory

open Finset

/-- **Tail bound for a minimum-defeat-radius tournament estimator.**
Let finitely many candidates have symmetric real dissimilarities and let observations
follow a law on a finite alphabet. For every pair farther apart than a nonnegative cutoff,
a comparison marks at least one candidate as defeated. Then some selection rule, choosing for
each observation a candidate that minimizes the largest distance to any opponent that defeated
it beyond the cutoff (zero if none did), satisfies the following bound. For every reference
candidate and every radius strictly above the cutoff, the probability that the selection is at
least that far away is at most the sum, over opponents at least that far away, of their
probabilities of defeating the reference. The dictionary must be nonempty; the same
inequality holds for unnormalized nonnegative observation masses.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §32.2.2, proof of Theorem 32.9, (32.33)–(32.35), p. 615, for selecting
a minimum defeat radius and comparing it to the reference radius in Hellinger testing. The
weighted union bound for symmetric dissimilarities, allowing both candidates to lose and any
radius strictly above the cutoff, is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem birge_tournament_tail {J X : Type*} [Fintype J] [Nonempty J] [Fintype X]
    (d : J → J → ℝ) (sym : ∀ i j, d i j = d j i) (cut : ℝ) (hc : 0 ≤ cut)
    (lose : X → J → J → Bool) (duel : ∀ x i j, cut < d i j → lose x i j ∨ lose x j i) :
    let score := fun x i => univ.sup' univ_nonempty fun j =>
      if cut < d i j ∧ lose x i j then d i j else 0
    ∃ pick : X → J, (∀ x j, score x (pick x) ≤ score x j) ∧
      ∀ (p : X → ℝ), (∀ x, 0 ≤ p x) → ∀ j t, cut < t →
        (∑ x, if t ≤ d j (pick x) then p x else 0) ≤
          ∑ k, if t ≤ d j k then ∑ x, if lose x j k then p x else 0 else 0 := by
  classical
  intro score
  choose pick hmem best using fun x => exists_min_image univ (score x) univ_nonempty
  have hb x j := best x j (mem_univ _)
  refine ⟨pick,hb,?_⟩; intro p hp j t ht
  have witness x (hh : t ≤ d j (pick x)) : ∃ k, t ≤ d j k ∧ lose x j k := by
    have d0 := ht.trans_le hh
    have forced : t ≤ score x j := by
      rcases duel x j (pick x) d0 with h | h
      · have hm := le_sup' (fun k => if cut<d j k ∧ lose x j k then d j k else 0)
          (mem_univ (pick x))
        exact hh.trans (by simpa [h,d0] using hm)
      · have h' := le_sup'
          (fun k => if cut<d (pick x) k ∧ lose x (pick x) k then d (pick x) k else 0) (mem_univ j)
        have hm : d j (pick x) ≤ score x (pick x) := by simpa [h,d0,sym (pick x) j] using h'
        exact hh.trans (hm.trans (hb x j))
    obtain ⟨k,_,eq⟩ := exists_mem_eq_sup' univ_nonempty
      (fun k => if cut<d j k ∧ lose x j k then d j k else 0)
    change t ≤ univ.sup' _ _ at forced; rw [eq] at forced
    split at forced <;> rename_i h
    · exact ⟨k,forced,h.2⟩
    · linarith
  have mass (x) : (if t ≤ d j (pick x) then p x else 0) ≤
      ∑ k, if t ≤ d j k ∧ lose x j k then p x else 0 := by
    have nn k : 0 ≤ (if t ≤ d j k ∧ lose x j k then p x else 0) := by split <;> simp [hp]
    split <;> rename_i h
    · obtain ⟨k,hk,hl⟩ := witness x h
      simpa [hk,hl] using single_le_sum (fun i (_ : i∈univ) => nn i) (mem_univ k)
    · exact sum_nonneg fun k _ => nn k
  refine (sum_le_sum (s := univ) fun x _ => mass x).trans_eq ?_; rw [sum_comm]
  apply sum_congr rfl; intro k _; by_cases h : t ≤ d j k <;> simp [h]

end InformationTheory
