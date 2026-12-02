/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeightedFilePlacements
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Goldman–Joichi–White factorization of the rook numbers of a Ferrers board

This module proves that, for `m = 1`, the weight of a file placement is `1` on rook placements
and `0` on all other file placements, so the weighted file numbers `f_{k,1}` equal the rook
numbers `r_{k,1}`. The Goldman–Joichi–White factorization then follows from the factorization
`weightedFileNumber_factorization` for weighted file numbers.
-/

namespace MetaMathlibExt

namespace rookNumber_factorization

open Finset

private theorem falling_one_one_apply (f : ℕ) :
    mFallingFactorial 1 f 1 = if f ≤ 1 then 1 else 0 := by
  rcases Nat.lt_or_ge f 2 with h | h
  · rcases f with _ | _ | f
    · simp [mFallingFactorial]
    · simp [mFallingFactorial]
    · omega
  · simp only [show ¬ f ≤ 1 by omega, ↓reduceIte]
    exact prod_eq_zero (f := fun i : ℕ => (1 : ℤ) - ((1 : ℕ) : ℤ) * i)
      (mem_range.mpr h : 1 ∈ range f) (by simp)

private theorem weight_one (F : Finset (ℕ × ℕ)) :
    filePlacementWeight 1 F = if (F.image fun c => c.2 / 1).card = F.card then 1 else 0 := by
  simp only [Nat.div_one]
  unfold filePlacementWeight
  simp_rw [falling_one_one_apply]
  by_cases h : (F.image Prod.snd).card = F.card
  · simp only [h, ↓reduceIte]
    refine prod_eq_one fun j hj => ?_
    have hle : (F.filter fun c => c.2 = j).card ≤ 1 := by
      rw [card_le_one]
      intro a ha d hd
      exact (card_image_iff.mp h) (mem_filter.mp ha).1 (mem_filter.mp hd).1
        ((mem_filter.mp ha).2.trans (mem_filter.mp hd).2.symm)
    simp [hle]
  · simp only [h, ↓reduceIte]
    have hni : ¬ Set.InjOn Prod.snd (F : Set (ℕ × ℕ)) := fun hi => h (card_image_of_injOn hi)
    simp only [Set.InjOn, not_forall] at hni
    obtain ⟨a, ha, d, hd, he, hne⟩ := hni
    have hsub : ({a, d} : Finset (ℕ × ℕ)) ⊆ F.filter fun c => c.2 = a.2 := by
      intro e he'
      rcases mem_insert.mp he' with rfl | he'
      · exact mem_filter.mpr ⟨ha, rfl⟩
      · rw [mem_singleton.mp he']
        exact mem_filter.mpr ⟨hd, he.symm⟩
    have h2 : 2 ≤ (F.filter fun c => c.2 = a.2).card := by
      have := card_le_card hsub
      rwa [card_pair hne] at this
    refine prod_eq_zero (i := a.2) (mem_image_of_mem _ ha) ?_
    simp only [show ¬ (F.filter fun c => c.2 = a.2).card ≤ 1 by omega, ↓reduceIte]

/-- At `m = 1`, weighted file numbers are the ordinary rook numbers. -/
public theorem weightedFileNumber_one (b : List ℕ) (k : ℕ) :
    weightedFileNumber 1 b k = levelRookNumber 1 b k := by
  unfold weightedFileNumber levelRookNumber levelRookPlacements
  simp_rw [weight_one]
  rw [Finset.filter_filter, Finset.sum_boole]
  congr 2
  ext F
  simp only [mem_filter]
  tauto

end rookNumber_factorization

open rookNumber_factorization in
/-- **Goldman–Joichi–White factorization theorem.** Let $B = (b_1, \dots, b_n)$ be a Ferrers
board, that is $b_1 \le \dots \le b_n$, and let $r_k(B) = r_{k,1}(B)$ be the number of placements
of $k$ non-attacking rooks on $B$ (no two in the same row or column). Then for every integer $x$,
$$
\sum_{k=0}^{n} r_k(B)\, x\downarrow_{n-k} = \prod_{i=1}^{n} \bigl(x + b_i - (i-1)\bigr),
$$
where $x\downarrow_j = x(x-1)\cdots(x-j+1)$ is the falling factorial, the $m$-falling factorial
for $m = 1$.

Source: Kenny Barrese, *Weighted File Placements on Singleton Boards*, INTEGERS 24 (2024),
Article A58, Theorem 1 (Goldman, Joichi and White) (`integers-2024-A58-thm-1`). -/
public theorem rookNumber_factorization (b : List ℕ) (hb : b.Pairwise (· ≤ ·)) (x : ℤ) :
    ∑ k ∈ Finset.range (b.length + 1),
        (levelRookNumber 1 b k : ℤ) * mFallingFactorial x (b.length - k) 1 =
      ∏ i ∈ Finset.range b.length, (x + b.getD i 0 - i) := by
  have h := weightedFileNumber_factorization 1 le_rfl b hb x
  simpa [weightedFileNumber_one] using h

end MetaMathlibExt
