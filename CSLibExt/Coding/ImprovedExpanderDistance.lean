/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ExpanderCodeDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Improved minimum distance of a binary expander code

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.3, Theorem 11.3.8, p. 214.
-/

public section

namespace Cslib.CodingTheory

open Finset

/-- **Improved expander-code distance.** Let $G$ be a finite simple graph with disjoint vertex
sets $L$ and $R$, with every edge joining $L$ to $R$. Each vertex of $L$ has degree $c>0$.
For $T\subseteq L$, let $N_R(T)$ be the set of vertices of $R$ adjacent to a vertex of $T$.
Let $k$ be a nonnegative integer and let $\varepsilon<1/2$ be real. Suppose every nonempty
$T\subseteq L$ of size at most $k$ satisfies $|N_R(T)|\ge c(1-\varepsilon)|T|$.
Then the binary code on $L$ with an even-parity check at each vertex of $R$ has minimum
distance at least $\lceil 2(1-\varepsilon)k\rceil$, with infinite distance for the zero code.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.3.3, Theorem 11.3.8, p. 214, gives the binary distance bound
$2(1-\varepsilon)\gamma n$ and its proof chooses a set of size $\gamma n$. Here the expansion
cutoff is an integer $k$ and the distance bound is $\lceil 2(1-\varepsilon)k\rceil$, with
infinite distance for the zero code. -/
theorem expanderCode_minDist_ge_two_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L R : Finset V)
    (hb : G.IsBipartiteWith (L : Set V) (R : Set V)) {c k : ℕ} (hc : 0 < c)
    (hdeg : ∀ v ∈ L, G.degree v = c) {ε : ℝ} (hε : ε < 1 / 2)
    (hN : ∀ T ⊆ L, T.Nonempty → T.card ≤ k →
      (c : ℝ) * (1 - ε) * T.card ≤ (R.filter fun v ↦ 0 < (T.bipartiteBelow G.Adj v).card).card) :
    (⌈2 * (1 - ε) * k⌉₊ : ℕ∞) ≤ (expanderCode G L R).minDist := by
  classical
  let N (T : Finset V) := R.filter fun v ↦ 0 < (T.bipartiteBelow G.Adj v).card
  let U (T : Finset V) := R.filter fun v ↦ (T.bipartiteBelow G.Adj v).card = 1
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [LinearCode.minDist_eq_minWeight, LinearCode.le_minWeight_iff]
  intro x hx hx₀
  suffices h : 2 * (1-ε) * k ≤ (hammingNorm x : ℝ) by exact_mod_cast Nat.ceil_le.mpr h
  by_contra! hsmall
  have h := lt_hammingNorm_of_uniqueNeighbor G L R hx hx₀ (k := hammingNorm x) (by
    intro S hSL hSn hsize
    have hcount := ((G.unique_neighbor_expansion hb c).1 (fun v hv ↦ (hdeg v hv).le) S hSL).1
    have hcS : 2 * ((N S).card : ℝ) ≤ (U S).card + (c : ℝ) * S.card := by exact_mod_cast hcount
    have hmany : (c : ℝ) * S.card < 2 * ((N S).card : ℝ) := by
      by_cases hs : S.card ≤ k
      · have he : (c : ℝ) * (1-ε) * S.card ≤ (N S).card := hN S hSL hSn hs
        have hpos : 0 < (c : ℝ) * S.card := mul_pos hc' (by exact_mod_cast hSn.card_pos)
        nlinarith only [he, mul_pos hpos (show 0 < 1 - 2*ε by linarith)]
      · obtain ⟨T, hTS, hTk⟩ := exists_subset_card_eq (le_of_not_ge hs)
        have hk : 0 < k := by
          by_contra! h
          have hk₀ := Nat.eq_zero_of_le_zero h
          simp only [hk₀, Nat.cast_zero, mul_zero] at hsmall
          exact (Nat.cast_nonneg _).not_gt hsmall
        have he := hN T (hTS.trans hSL) (card_pos.mp (hTk ▸ hk)) hTk.le
        have hsub : N T ⊆ N S := by
          intro v hv
          obtain ⟨hvR, hT⟩ := mem_filter.mp hv
          obtain ⟨u, hu⟩ := card_pos.mp hT
          exact mem_filter.mpr ⟨hvR, card_pos.mpr ⟨u, mem_filter.mpr
            ⟨hTS (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩⟩⟩
        have hcov : (c : ℝ) * (1-ε) * k ≤ (N S).card := by
          rw [← hTk]; exact he.trans (by exact_mod_cast card_le_card hsub)
        nlinarith only [hcov, mul_lt_mul_of_pos_left (hsize.trans_lt hsmall) hc']
    have hu : 0 < ((U S).card : ℝ) := by linarith
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (U S).card by exact_mod_cast hu)
    exact ⟨v, (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩)
  exact (lt_irrefl _ h)

end Cslib.CodingTheory
