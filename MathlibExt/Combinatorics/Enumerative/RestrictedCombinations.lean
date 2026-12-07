/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.LinearCombination

/-!
# Combinations without specified separations: generating functions

The main result is `restrictedCombination_genFun_eq_tiling_genFun`: the bivariate
generating function of the restricted combinations is, up to the shift by the largest
forbidden difference and the initial segment of the tiling generating function, the
generating function of the restricted-overlap tilings.

For forbidden differences 1 and 4, the next membership bit depends only on the last four
bits. The eight reachable windows give a system of linear equations for the generating series.
For differences 1 and 5, recording only the future positions blocked by those bits gives eleven
reachable states and a corresponding system of linear equations. The same blocked-position
recurrence gives eighteen reachable states for forbidden differences 1 and 6.

When $p < q < 2p$, we also count subsets of the first $n$ positive positions that
avoid the differences in $\{1,\dots,q\} \setminus \{p\}$. A maximal run of $j+1$
positions at gap $p$ becomes a part of size $q+1+jp$; unoccupied cells outside
these parts become unit parts. The resulting compositions have size $n+q$.

## References

- Michael A. Allen, *Connections Between Combinations Without Specified Separations and
  Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
  Sequences 28 (2025), Article 25.3.7, pp. 1–27; Theorem 1, Corollary 7, Propositions 9–11,
  and Theorem 19 with Figure 8 (p. 18).
- Michael A. Allen, *Combinations without specified separations*, Communications in
  Combinatorics and Optimization 11(2) (2026), pp. 695–711, Section 2, Theorems 1 and 2.
- The proof for differences 1 and 6 adapts `OneFive.transfer_elimination` and
  `restrictedCombinationTotal_one_five_genFun` from this module
  (`MathlibExt.Combinatorics.Enumerative.RestrictedCombinations`).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Restricted combinations.** For a finite set $Q$ of natural numbers and $n, k \ge 0$, the
restricted combinations are the $k$-element subsets $s$ of $\{1, \dots, n\}$ such that
$b - a \notin Q$ for all $a, b \in s$ with $a < b$. Since only distinct elements are compared,
whether $0 \in Q$ makes no difference.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Section 1. -/
public def restrictedCombinations (Q : Finset ℕ) (n k : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 n).powersetCard k).filter fun s => ∀ a ∈ s, ∀ b ∈ s, a < b → b - a ∉ Q

/-- **Number of restricted combinations.** For a finite set $Q$ of natural numbers and natural
numbers $n$ and $k$, $S^Q_{n,k}$ is the number of $k$-subsets of $\{1, \dots, n\}$ in which no
two distinct elements differ by an element of $Q$.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Section 1. -/
public def restrictedCombinationCount (Q : Finset ℕ) (n k : ℕ) : ℕ :=
  (restrictedCombinations Q n k).card

/-- **Weighted enumeration of restricted combinations.** Summing a weight depending only on
subset size over all subsets of `{1, …, n}` avoiding the differences in `Q` is the same as
weighting the restricted combination counts by size. -/
public theorem sum_restrictedCombinationCount_mul {R : Type*} [Semiring R]
    (Q : Finset ℕ) (n : ℕ) (w : ℕ → R) :
    (∑ k ∈ Finset.range (n + 1), (restrictedCombinationCount Q n k : R) * w k) =
      ∑ s ∈ (Finset.Icc 1 n).powerset.filter
        (fun s => ∀ a ∈ s, ∀ b ∈ s, a < b → b - a ∉ Q), w s.card := by
  let u := (Finset.Icc 1 n).powerset.filter (fun s => ∀ a ∈ s, ∀ b ∈ s, a < b → b - a ∉ Q)
  have hu (s : Finset ℕ) (hs : s ∈ u) : s.card ∈ Finset.range (n + 1) := by
    have h := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le h)
  change _ = ∑ s ∈ u, w s.card
  rw [← Finset.sum_fiberwise_of_maps_to' hu w]
  apply Finset.sum_congr rfl
  intro k _
  have hk : u.filter (fun s => s.card = k) = restrictedCombinations Q n k := by
    ext s
    simp only [u, restrictedCombinations, Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_powersetCard]
    tauto
  simp only [hk, restrictedCombinationCount, Finset.sum_const, nsmul_eq_mul]

/-- **Restricted-overlap tilings.** Let $Q$ be a finite set of natural numbers and let $q$ be its
largest element ($q = 0$ if $Q$ is empty). The $Q$-comb is a piece of length $q + 1$ whose cell
$0$ and cells $j \in Q$ are teeth and whose other cells are gaps. A restricted-overlap tiling of an
$n$-board (cells $0, \dots, n - 1$) with squares and $k$ $Q$-combs is recorded by the set $P$ of
the start cells of its combs, with squares filling the cells that no tooth covers. The
restricted-overlap tilings are the $k$-element sets $P$ of natural numbers $s$ with $s + q < n$
(each comb fits on the board) such that $s \ne s' + j$ for all $s, s' \in P$ and all nonzero
$j \in Q$ (no comb's leftmost cell is covered by a non-leftmost tooth of another comb).

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Section 1. -/
public def restrictedOverlapTilings (Q : Finset ℕ) (n k : ℕ) : Finset (Finset ℕ) :=
  (((Finset.range n).filter fun s => s + Q.sup id < n).powersetCard k).filter
    fun P => ∀ s ∈ P, ∀ s' ∈ P, ∀ j ∈ Q, j ≠ 0 → s ≠ s' + j

/-- **Number of restricted-overlap tilings.** For a finite set $Q$ of natural numbers and natural
numbers $n$ and $k$, $B^Q_{n,k}$ is the number of restricted-overlap tilings of an $n$-board with
squares and $k$ $Q$-combs.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Section 1. -/
public def restrictedOverlapTilingCount (Q : Finset ℕ) (n k : ℕ) : ℕ :=
  (restrictedOverlapTilings Q n k).card

namespace restrictedCombination_genFun_eq_tiling_genFun

private theorem mem_restrictedCombinations (Q : Finset ℕ) (n k : ℕ) (s : Finset ℕ) :
    s ∈ restrictedCombinations Q n k ↔
      s ⊆ Finset.Icc 1 n ∧ s.card = k ∧
        ∀ a ∈ s, ∀ b ∈ s, a < b → b - a ∉ Q := by
  simp only [restrictedCombinations, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

private theorem mem_restrictedOverlapTilings (Q : Finset ℕ) (n k : ℕ) (P : Finset ℕ) :
    P ∈ restrictedOverlapTilings Q n k ↔
      P ⊆ (Finset.range n).filter (fun s => s + Q.sup id < n) ∧ P.card = k ∧
        ∀ s ∈ P, ∀ s' ∈ P, ∀ j ∈ Q, j ≠ 0 → s ≠ s' + j := by
  simp only [restrictedOverlapTilings, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

private theorem count_eq (Q : Finset ℕ) (n k : ℕ) :
    restrictedCombinationCount Q n k =
      restrictedOverlapTilingCount Q (n + Q.sup id) k := by
  unfold restrictedCombinationCount restrictedOverlapTilingCount
  apply Finset.card_nbij' (fun s => s.image (· - 1)) (fun P => P.image (· + 1))
  · intro s hs
    simp only [Finset.mem_coe] at hs
    rw [mem_restrictedCombinations] at hs
    change (s.image (· - 1)) ∈ restrictedOverlapTilings Q (n + Q.sup id) k
    rw [mem_restrictedOverlapTilings]
    obtain ⟨hsub, hcard, hcond⟩ := hs
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      have := hsub ha
      simp only [Finset.mem_Icc] at this
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · have hinj : Set.InjOn (· - 1) s := by
        intro a ha b hb hab
        have ha2 := hsub ha
        have hb2 := hsub hb
        simp only [Finset.mem_Icc] at ha2 hb2
        simp only at hab
        omega
      rw [Finset.card_image_of_injOn hinj]
      exact hcard
    · intro t ht t' ht' j hj hj0 h_eq
      simp only [Finset.mem_image] at ht ht'
      obtain ⟨a, ha, rfl⟩ := ht
      obtain ⟨b, hb, rfl⟩ := ht'
      have ha2 := hsub ha
      have hb2 := hsub hb
      simp only [Finset.mem_Icc] at ha2 hb2
      have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      by_cases hlt : b < a
      · have hnot := hcond b hb a ha hlt
        apply hnot
        rw [show a - b = j by omega]
        exact hj
      · omega
  · intro P hP
    simp only [Finset.mem_coe] at hP
    rw [mem_restrictedOverlapTilings] at hP
    change (P.image (· + 1)) ∈ restrictedCombinations Q n k
    rw [mem_restrictedCombinations]
    obtain ⟨hsub, hcard, hcond⟩ := hP
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      have ha2 := hsub ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha2
      simp only [Finset.mem_Icc]
      omega
    · have hinj : Set.InjOn (· + 1) P := by
        intro a _ b _ hab
        simp only at hab
        omega
      rw [Finset.card_image_of_injOn hinj]
      exact hcard
    · intro a ha b hb hab
      simp only [Finset.mem_image] at ha hb
      obtain ⟨p, hp, rfl⟩ := ha
      obtain ⟨p', hp', rfl⟩ := hb
      have hp2 := hsub hp
      have hp'2 := hsub hp'
      simp only [Finset.mem_filter, Finset.mem_range] at hp2 hp'2
      have hdiff : p' - p ∈ Q → False := by
        intro hmem
        have hne : p' - p ≠ 0 := by omega
        exact hcond p' hp' p hp (p' - p) hmem hne (by omega)
      intro hmem
      apply hdiff
      have hEq : p' - p = p' + 1 - (p + 1) := by omega
      rw [hEq]
      exact hmem
  · intro s hs
    simp only [Finset.mem_coe] at hs
    rw [mem_restrictedCombinations] at hs
    obtain ⟨hsub, hcard, hcond⟩ := hs
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
      have := hsub ha
      simp only [Finset.mem_Icc] at this
      have : a - 1 + 1 = a := by omega
      rw [this] at *
      exact ha
    · intro hx
      exact ⟨x - 1, ⟨x, hx, by simp⟩, by
        have := hsub hx
        simp only [Finset.mem_Icc] at this
        omega⟩
  · intro P hP
    simp only [Finset.mem_coe] at hP
    rw [mem_restrictedOverlapTilings] at hP
    obtain ⟨hsub, hcard, hcond⟩ := hP
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
      have : a + 1 - 1 = a := by omega
      rw [this] at *
      exact ha
    · intro hx
      exact ⟨x + 1, ⟨x, hx, by simp⟩, by simp⟩

private theorem tilingCount_eq_zero_of_lt (Q : Finset ℕ) {m k : ℕ}
    (hm : m < Q.sup id) (hk : 1 ≤ k) :
    restrictedOverlapTilingCount Q m k = 0 := by
  unfold restrictedOverlapTilingCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP
  rw [mem_restrictedOverlapTilings] at hP
  obtain ⟨hsub, hcard, -⟩ := hP
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  have := hsub hs
  simp only [Finset.mem_filter, Finset.mem_range] at this
  omega

private theorem tilingCount_zero (Q : Finset ℕ) (m : ℕ) :
    restrictedOverlapTilingCount Q m 0 = 1 := by
  unfold restrictedOverlapTilingCount
  have hset : restrictedOverlapTilings Q m 0 = {∅} := by
    ext P
    simp only [Finset.mem_singleton]
    constructor
    · intro hP
      rw [mem_restrictedOverlapTilings] at hP
      exact Finset.card_eq_zero.mp hP.2.1
    · intro hP
      subst hP
      rw [mem_restrictedOverlapTilings]
      refine ⟨by simp, by simp, by simp⟩
  rw [hset, Finset.card_singleton]

private theorem tilingCount_eq_zero_of_gt (Q : Finset ℕ) {m k : ℕ}
    (hq : Q.sup id ≤ m) (hk : m - Q.sup id < k) :
    restrictedOverlapTilingCount Q m k = 0 := by
  unfold restrictedOverlapTilingCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP
  rw [mem_restrictedOverlapTilings] at hP
  obtain ⟨hsub, hcard, -⟩ := hP
  have hle : P.card ≤ m - Q.sup id := by
    calc P.card ≤ ((Finset.range m).filter (fun s => s + Q.sup id < m)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range (m - Q.sup id)).card := by
          apply Finset.card_le_card
          intro x hx
          have hx' := hx
          simp only [Finset.mem_filter, Finset.mem_range] at hx'
          obtain ⟨-, hlt⟩ := hx'
          simp only [Finset.mem_range]
          omega
      _ = m - Q.sup id := Finset.card_range _
  omega

private theorem polynomial_eq (Q : Finset ℕ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
        (restrictedOverlapTilingCount Q m k : Polynomial ℤ) * Polynomial.X ^ k) =
      if m < Q.sup id then 1 else
        ∑ k ∈ Finset.range (m - Q.sup id + 1),
          (restrictedCombinationCount Q (m - Q.sup id) k : Polynomial ℤ) *
            Polynomial.X ^ k := by
  by_cases hm : m < Q.sup id
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · simp [tilingCount_zero]
    · intro k _ hk0
      have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rw [tilingCount_eq_zero_of_lt Q hm hk]
      simp
    · intro h0
      simp at h0
  · simp only [hm, ↓reduceIte]
    have hq : Q.sup id ≤ m := Nat.le_of_not_lt hm
    have hsum : (∑ k ∈ Finset.range (m - Q.sup id + 1),
          (restrictedOverlapTilingCount Q m k : Polynomial ℤ) * Polynomial.X ^ k) =
        ∑ k ∈ Finset.range (m + 1),
          (restrictedOverlapTilingCount Q m k : Polynomial ℤ) * Polynomial.X ^ k := by
      apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
      intro k hk hknot
      have hknot2 : ¬ k < m - Q.sup id + 1 := fun hlt => hknot (Finset.mem_range.mpr hlt)
      rw [tilingCount_eq_zero_of_gt Q hq (by omega)]
      simp
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    have hEq : restrictedOverlapTilingCount Q m k =
        restrictedCombinationCount Q (m - Q.sup id) k := by
      have h := count_eq Q (m - Q.sup id) k
      rw [show m - Q.sup id + Q.sup id = m by omega] at h
      exact h.symm
    rw [hEq]

private theorem coeff_sum_X_pow (Q : Finset ℕ) (m : ℕ) :
    PowerSeries.coeff (R := Polynomial ℤ) m
        (∑ n ∈ Finset.range (Q.sup id),
          (PowerSeries.X : PowerSeries (Polynomial ℤ)) ^ n) =
      if m < Q.sup id then (1 : Polynomial ℤ) else 0 := by
  rw [map_sum]
  simp only [PowerSeries.coeff_X_pow]
  by_cases hm : m < Q.sup id
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single m]
    · simp
    · intro n _ hne
      simp [Ne.symm hne]
    · simp [hm]
  · simp only [hm, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro n hn
    simp only [Finset.mem_range] at hn
    simp [show m ≠ n by omega]

end restrictedCombination_genFun_eq_tiling_genFun

/-- **Generating functions of restricted combinations and restricted-overlap tilings.** Let $Q$
be a finite set of natural numbers and let $q$ be its largest element ($q = 0$ if $Q$ is empty).
Write $S^Q_{n,k}$ for the number of $k$-subsets of $\{1, \dots, n\}$ in which no two elements
differ by an element of $Q$, and $B^Q_{n,k}$ for the number of restricted-overlap tilings of an
$n$-board with squares and $k$ $Q$-combs. In the ring $\mathbb{Z}[y][[x]]$ of power series in
$x$ with coefficients in $\mathbb{Z}[y]$, let
$g^Q(x, y) = \sum_{n \ge 0} \sum_{k=0}^{n} S^Q_{n,k} x^n y^k$ and
$G(x, y) = \sum_{n \ge 0} \sum_{k=0}^{n} B^Q_{n,k} x^n y^k$. Then
$$x^q g^Q(x, y) = G(x, y) - \sum_{n=0}^{q-1} x^n.$$

This is the paper's formula $g^Q = \bigl(G - (1 - x^q)/(1 - x)\bigr)/x^q$ with the denominators
cleared.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Corollary 7. -/
public theorem restrictedCombination_genFun_eq_tiling_genFun (Q : Finset ℕ) :
    PowerSeries.X ^ Q.sup id * PowerSeries.mk (fun n => ∑ k ∈ Finset.range (n + 1),
        (restrictedCombinationCount Q n k : Polynomial ℤ) * Polynomial.X ^ k) =
      PowerSeries.mk (fun n => ∑ k ∈ Finset.range (n + 1),
        (restrictedOverlapTilingCount Q n k : Polynomial ℤ) * Polynomial.X ^ k) -
        ∑ n ∈ Finset.range (Q.sup id), PowerSeries.X ^ n := by
  apply PowerSeries.ext
  intro m
  have hsum : PowerSeries.coeff m
      (∑ n ∈ Finset.range (Q.sup id), (PowerSeries.X : PowerSeries (Polynomial ℤ)) ^ n) =
      if m < Q.sup id then 1 else 0 :=
    restrictedCombination_genFun_eq_tiling_genFun.coeff_sum_X_pow Q m
  rw [PowerSeries.coeff_X_pow_mul', map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  simp only [hsum, restrictedCombination_genFun_eq_tiling_genFun.polynomial_eq]
  by_cases hm : m < Q.sup id
  · have hle : ¬ Q.sup id ≤ m := by omega
    simp only [hle, hm, ↓reduceIte]
    simp
  · have hle : Q.sup id ≤ m := Nat.le_of_not_lt hm
    simp only [hle, hm, ↓reduceIte]
    simp

end

@[expose] public section

/-- **Number of subsets avoiding a set of differences.** For a finite set $Q$ of natural numbers
and $n \ge 0$, $S^Q_n$ is the number of subsets of $\{1, \dots, n\}$ in which no two distinct
elements differ by an element of $Q$. That is, $S^Q_n = \sum_{k=0}^{n} S^Q_{n,k}$, where
$S^Q_{n,k}$ is the number of such subsets with $k$ elements.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Section 1. -/
public def restrictedCombinationTotal (Q : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), restrictedCombinationCount Q n k

/-- **Restricted combinations and restricted-overlap tilings.** Let $Q$ be a finite set of
natural numbers and let $q$ be its largest element ($q = 0$ if $Q$ is empty). Write
$S^Q_{n,k}$ for the number of $k$-subsets of $\{1, \dots, n\}$ in which no two distinct
elements differ by an element of $Q$, $S^Q_n = \sum_{k=0}^{n} S^Q_{n,k}$, and $B^Q_{m,k}$ for
the number of restricted-overlap tilings of an $m$-board with squares and $k$ $Q$-combs. Then
for all natural numbers $n$ and $k$, $S^Q_{n,k} = B^Q_{n+q,k}$ and
$S^Q_n = \sum_{j=0}^{n+q} B^Q_{n+q,j}$.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Theorem 1. -/
public theorem restrictedCombinationCount_eq_restrictedOverlapTilingCount
    (Q : Finset ℕ) (n k : ℕ) :
    restrictedCombinationCount Q n k = restrictedOverlapTilingCount Q (n + Q.sup id) k ∧
      restrictedCombinationTotal Q n = ∑ j ∈ Finset.range (n + Q.sup id + 1),
        restrictedOverlapTilingCount Q (n + Q.sup id) j := by
  refine ⟨restrictedCombination_genFun_eq_tiling_genFun.count_eq Q n k, ?_⟩
  have h := congrArg (Polynomial.eval (1 : ℤ))
    (restrictedCombination_genFun_eq_tiling_genFun.polynomial_eq Q (n + Q.sup id))
  have hq : ¬ n + Q.sup id < Q.sup id := by omega
  simp only [hq, ↓reduceIte, Nat.add_sub_cancel, Polynomial.eval_finsetSum,
    Polynomial.eval_mul_X_pow, Polynomial.eval_natCast, one_pow, mul_one] at h
  unfold restrictedCombinationTotal
  exact_mod_cast h.symm

end

/-- **Computing the total number of restricted combinations.** For a finite set `Q` of natural
numbers and a natural number `n`, `restrictedCombinationTotal Q n` is the cardinality of the
family of subsets of `{1, …, n}` in which no two distinct elements differ by an element of `Q`. -/
public theorem restrictedCombinationTotal_eq_card_filter (Q : Finset ℕ) (n : ℕ) :
    restrictedCombinationTotal Q n =
      ((Finset.Icc 1 n).powerset.filter (fun s => ∀ a ∈ s, ∀ b ∈ s, a < b → b - a ∉ Q)).card := by
  unfold restrictedCombinationTotal
  simpa using sum_restrictedCombinationCount_mul Q n (fun _ => (1 : ℕ))

namespace RestrictedTransfer

private def succEmbedding : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩

/-- Prepend a bit and shift all occupied suffix positions by one. -/
private def prepend (b : Bool) (s : Finset ℕ) : Finset ℕ :=
  if b then insert 1 (s.map succEmbedding) else s.map succEmbedding

private theorem mem_prepend {b : Bool} {s : Finset ℕ} {a : ℕ} :
    a ∈ prepend b s ↔ (a = 1 ∧ b = true) ∨ ∃ i ∈ s, a = i + 1 := by
  cases b <;> simp [prepend, succEmbedding, Finset.mem_map, eq_comm]

private theorem one_mem_prepend {b : Bool} {s : Finset ℕ} (hs : 0 ∉ s) :
    1 ∈ prepend b s ↔ b = true := by
  simp [mem_prepend, hs]

private theorem succ_mem_prepend {b : Bool} {s : Finset ℕ} {a : ℕ} (ha : 0 < a) :
    a + 1 ∈ prepend b s ↔ a ∈ s := by
  simp [mem_prepend, Nat.ne_of_gt ha]

private theorem prepend_subset {b : Bool} {s : Finset ℕ} {n : ℕ}
    (hs : s ⊆ Finset.Icc 1 n) : prepend b s ⊆ Finset.Icc 1 (n + 1) := by
  intro a ha
  rcases mem_prepend.mp ha with ⟨rfl, _⟩ | ⟨i, hi, rfl⟩
  · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  · have := Finset.mem_Icc.mp (hs hi)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private theorem recover_prepend {b : Bool} {t : Finset ℕ} {n : ℕ}
    (ht : t ⊆ Finset.Icc 1 (n + 1)) (hb : 1 ∈ t ↔ b = true) :
    ∃ s ⊆ Finset.Icc 1 n, prepend b s = t := by
  let s := (t.erase 1).preimage succEmbedding succEmbedding.injective.injOn
  have hs (i : ℕ) : i ∈ s ↔ i + 1 ≠ 1 ∧ i + 1 ∈ t := by
    rw [Finset.mem_preimage, Finset.mem_erase]
    rfl
  refine ⟨s, ?_, ?_⟩
  · intro i hi
    obtain ⟨hne, hmem⟩ := (hs i).1 hi
    have := Finset.mem_Icc.mp (ht hmem)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · ext a
    simp only [mem_prepend, hs]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨i, ⟨_, hi⟩, rfl⟩)
      · exact hb.2 h
      · exact hi
    · intro ha
      by_cases he : a = 1
      · exact Or.inl ⟨he, hb.1 (he ▸ ha)⟩
      · have := (Finset.mem_Icc.mp (ht ha)).1
        exact Or.inr ⟨a - 1, ⟨by omega, by rwa [show a - 1 + 1 = a by omega]⟩, by omega⟩

private theorem card_filter_prepend (b : Bool) (n : ℕ)
    (suffix full : Finset (Finset ℕ)) (allowed : Prop) [Decidable allowed]
    (hsuffix : ∀ s ∈ suffix, s ⊆ Finset.Icc 1 n)
    (hfull : ∀ t ∈ full, t ⊆ Finset.Icc 1 (n + 1))
    (hprepend : ∀ s ⊆ Finset.Icc 1 n, prepend b s ∈ full ↔ allowed ∧ s ∈ suffix) :
    (full.filter fun t => (1 ∈ t ↔ b = true)).card = if allowed then suffix.card else 0 := by
  have zero_not_mem {s : Finset ℕ} (hs : s ⊆ Finset.Icc 1 n) : 0 ∉ s :=
    fun h => by simpa using (Finset.mem_Icc.mp (hs h)).1
  by_cases hb : allowed
  · rw [ite_eq_left hb]
    symm
    refine Finset.card_nbij (prepend b) ?_ ?_ ?_
    · intro s hs
      have hs' := hsuffix s hs
      exact Finset.mem_filter.mpr ⟨(hprepend s hs').2 ⟨hb, hs⟩, one_mem_prepend (zero_not_mem hs')⟩
    · intro s hs t ht he
      ext a
      by_cases ha : a = 0
      · simp [ha, zero_not_mem (hsuffix s hs), zero_not_mem (hsuffix t ht)]
      · have hpos := Nat.pos_of_ne_zero ha
        rw [← succ_mem_prepend (b := b) hpos, he, succ_mem_prepend hpos]
    · intro t ht
      obtain ⟨ht, hbit⟩ := Finset.mem_filter.mp ht
      obtain ⟨s, hs, rfl⟩ := recover_prepend (hfull t ht) hbit
      exact ⟨s, ((hprepend s hs).1 ht).2, rfl⟩
  · rw [ite_eq_right hb, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht, hbit⟩ := Finset.mem_filter.mp ht
    obtain ⟨s, hs, rfl⟩ := recover_prepend (hfull t ht) hbit
    exact hb ((hprepend s hs).1 ht).1

end RestrictedTransfer

namespace OneFour

open RestrictedTransfer

/-- The four preceding membership bits, oldest first. -/
private structure Window where
  first : Bool
  second : Bool
  third : Bool
  fourth : Bool

private def Window.shift (w : Window) (b : Bool) : Window :=
  ⟨w.second, w.third, w.fourth, b⟩

private def Window.allows (w : Window) (b : Bool) : Bool :=
  !b || (!w.first && !w.fourth)

private def zeroWindow : Window := ⟨false, false, false, false⟩

private def Separated (s : Finset ℕ) : Prop :=
  ∀ a ∈ s, a + 1 ∉ s ∧ a + 4 ∉ s

private instance (s : Finset ℕ) : Decidable (Separated s) :=
  inferInstanceAs (Decidable (∀ a ∈ s, a + 1 ∉ s ∧ a + 4 ∉ s))

private theorem separated_iff (s : Finset ℕ) :
    Separated s ↔ ∀ a ∈ s, ∀ b ∈ s, a < b → b - a ∉ ({1, 4} : Finset ℕ) := by
  simp only [Separated, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h a ha b hb hab hd
    rcases hd with hd | hd
    · exact (h a ha).1 (by rwa [show a + 1 = b by omega])
    · exact (h a ha).2 (by rwa [show a + 4 = b by omega])
  · intro h a ha
    exact ⟨fun hb => h a ha _ hb (by omega) (Or.inl (by omega)),
      fun hb => h a ha _ hb (by omega) (Or.inr (by omega))⟩

/-- A subset of the suffix is indicated by its occupied positions, numbered from 1.
The four implications rule out conflicts across the boundary with the preceding window. -/
private def Compatible (w : Window) (s : Finset ℕ) : Prop :=
  Separated s ∧ (w.first = true → 1 ∉ s) ∧ (w.second = true → 2 ∉ s) ∧
    (w.third = true → 3 ∉ s) ∧ (w.fourth = true → 1 ∉ s ∧ 4 ∉ s)

private instance (w : Window) (s : Finset ℕ) : Decidable (Compatible w s) := by
  unfold Compatible
  infer_instance

private def words (w : Window) (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter (Compatible w)

private theorem mem_words {w : Window} {n : ℕ} {s : Finset ℕ} :
    s ∈ words w n ↔ s ⊆ Finset.Icc 1 n ∧ Compatible w s := by
  simp only [words, Finset.mem_filter, Finset.mem_powerset]

private theorem total_eq_card_words (n : ℕ) :
    restrictedCombinationTotal {1, 4} n = (words zeroWindow n).card := by
  unfold restrictedCombinationTotal restrictedCombinationCount
  have hcard : (↑(words zeroWindow n) : Set (Finset ℕ)).MapsTo
      Finset.card (Finset.range (n + 1)) := by
    intro s hs
    have hle := Finset.card_le_card (mem_words.mp hs).1
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hcard]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ext s
  simp only [restrictedCombinations, Finset.mem_filter, Finset.mem_powersetCard, mem_words,
    Compatible, zeroWindow, Bool.false_eq_true, false_implies, and_true, separated_iff]
  tauto

private theorem separated_prepend {b : Bool} {s : Finset ℕ} (hs : 0 ∉ s) :
    Separated (prepend b s) ↔ Separated s ∧ (b = true → 1 ∉ s ∧ 4 ∉ s) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a ha
      have ha' : 0 < a := Nat.pos_of_ne_zero (fun he => hs (he ▸ ha))
      have hh := h (a + 1) ((succ_mem_prepend ha').2 ha)
      exact ⟨fun ha₁ => hh.1 ((succ_mem_prepend (by omega)).2 ha₁),
        fun ha₄ => hh.2 (by simpa [Nat.add_right_comm a 4 1] using
          (succ_mem_prepend (by omega)).2 ha₄)⟩
    · intro hb
      have hh := h 1 ((one_mem_prepend hs).2 hb)
      exact ⟨fun h1 => hh.1 ((succ_mem_prepend (by decide : 0 < 1)).2 h1),
        fun h4 => hh.2 ((succ_mem_prepend (by decide : 0 < 4)).2 h4)⟩
  · rintro ⟨h, hfirst⟩ a ha
    rcases mem_prepend.mp ha with ⟨rfl, hb⟩ | ⟨i, hi, rfl⟩
    · exact ⟨fun h1 => (hfirst hb).1 ((succ_mem_prepend (by decide : 0 < 1)).1 h1),
        fun h4 => (hfirst hb).2 ((succ_mem_prepend (by decide : 0 < 4)).1 h4)⟩
    · have hh := h i hi
      exact ⟨fun h1 => hh.1 ((succ_mem_prepend (by omega)).1 h1),
        fun h4 => hh.2 ((succ_mem_prepend (by omega)).1
          (by simpa [Nat.add_right_comm i 4 1] using h4))⟩

private theorem compatible_prepend {w : Window} {b : Bool} {s : Finset ℕ} (hs : 0 ∉ s) :
    Compatible w (prepend b s) ↔ w.allows b = true ∧ Compatible (w.shift b) s := by
  cases b <;> obtain ⟨a, c, d, e⟩ := w <;> cases a <;> cases e <;>
    simp [Compatible, Window.allows, Window.shift, separated_prepend hs, one_mem_prepend hs,
      succ_mem_prepend (by decide : 0 < 1), succ_mem_prepend (by decide : 0 < 2),
      succ_mem_prepend (by decide : 0 < 3), and_assoc, and_left_comm, and_comm]

private theorem card_words_filter (w : Window) (n : ℕ) (b : Bool) :
    ((words w (n + 1)).filter fun s => (1 ∈ s ↔ b = true)).card =
      if w.allows b then (words (w.shift b) n).card else 0 := by
  apply card_filter_prepend b n _ _ (w.allows b = true)
    (fun _ hs => (mem_words.mp hs).1) (fun _ ht => (mem_words.mp ht).1)
  intro s hs
  have h0 : 0 ∉ s := fun h => by simpa using (Finset.mem_Icc.mp (hs h)).1
  simp only [mem_words, prepend_subset hs, hs, true_and, compatible_prepend h0]

private theorem card_words_succ (w : Window) (n : ℕ) :
    (words w (n + 1)).card = (words (w.shift false) n).card +
      if w.allows true then (words (w.shift true) n).card else 0 := by
  have hfalse : ((words w (n + 1)).filter fun s => 1 ∉ s).card =
      (words (w.shift false) n).card := by
    simpa [Window.allows] using card_words_filter w n false
  have htrue : ((words w (n + 1)).filter fun s => 1 ∈ s).card =
      if w.allows true then (words (w.shift true) n).card else 0 := by
    simpa using card_words_filter w n true
  rw [← hfalse, ← htrue]
  simpa only [add_comm] using
    (Finset.card_filter_add_card_filter_not (s := words w (n + 1)) (fun s => 1 ∈ s)).symm

private theorem card_words_zero (w : Window) : (words w 0).card = 1 := by
  have h : Compatible w ∅ := by simp [Compatible, Separated]
  simp [words, Finset.filter_singleton, h]

open PowerSeries in
private noncomputable def series (w : Window) : PowerSeries ℤ :=
  mk fun n => ((words w n).card : ℤ)

open PowerSeries in
private theorem series_eq (w : Window) :
    series w = 1 + X * (series (w.shift false) +
      if w.allows true then series (w.shift true) else 0) := by
  ext n
  cases n with
  | zero => simp [series, card_words_zero]
  | succ n =>
    simp only [map_add, coeff_one, Nat.succ_ne_zero, ite_false, zero_add, coeff_succ_X_mul,
      series, coeff_mk, card_words_succ, Nat.cast_add]
    split <;> simp_all

end OneFour

open OneFour in
/-- **Generating function for subsets avoiding differences 1 and 4.** Let $S^{\{1,4\}}_n$ be the
number of subsets of $\{1, \dots, n\}$ in which no two elements differ by $1$ or by $4$. Then,
in the ring $\mathbb{Z}[[x]]$ of formal power series,
$$\Bigl(\sum_{n \ge 0} S^{\{1,4\}}_n x^n\Bigr)(1 - x - x^3 + x^4 - 2x^5 + x^6 - x^7) =
1 + x + x^2 + x^3 + 2x^4 + x^6.$$

This is the paper's formula for $\sum_{n \ge 0} S^{\{1,4\}}_n x^n$ as a quotient of the two
polynomials, with the denominator cleared.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Proposition 9. -/
public theorem restrictedCombinationTotal_one_four_genFun :
    PowerSeries.mk (fun n => (restrictedCombinationTotal {1, 4} n : ℤ)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 3 + PowerSeries.X ^ 4 - 2 * PowerSeries.X ^ 5 +
          PowerSeries.X ^ 6 - PowerSeries.X ^ 7) =
      1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 4 +
        PowerSeries.X ^ 6 := by
  simp_rw [total_eq_card_words]
  let x : PowerSeries ℤ := PowerSeries.X
  change series zeroWindow * (1 - x - x ^ 3 + x ^ 4 - 2 * x ^ 5 + x ^ 6 - x ^ 7) =
    1 + x + x ^ 2 + x ^ 3 + 2 * x ^ 4 + x ^ 6
  -- The empty window and the seven other windows without adjacent true bits.
  have h0000 := series_eq ⟨false, false, false, false⟩
  have h0001 := series_eq ⟨false, false, false, true⟩
  have h0010 := series_eq ⟨false, false, true, false⟩
  have h0100 := series_eq ⟨false, true, false, false⟩
  have h0101 := series_eq ⟨false, true, false, true⟩
  have h1000 := series_eq ⟨true, false, false, false⟩
  have h1001 := series_eq ⟨true, false, false, true⟩
  have h1010 := series_eq ⟨true, false, true, false⟩
  simp only [Window.shift, Window.allows, Bool.not_true, Bool.not_false, Bool.false_or,
    Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_true, ite_false, add_zero] at *
  -- Eliminate the seven nonempty windows from their transfer equations.
  unfold zeroWindow
  linear_combination (1 - x ^ 3 - x ^ 5) * h0000 + (x - x ^ 4 - x ^ 6) * h0001 +
    x ^ 2 * h0010 + (x ^ 3 + x ^ 5) * h0100 + x ^ 3 * h0101 +
    (x ^ 4 + x ^ 6) * h1000 + (x ^ 4 + x ^ 6) * h1001 + x ^ 4 * h1010

namespace RestrictedTransfer

private def Separated (Q s : Finset ℕ) : Prop :=
  ∀ a ∈ s, ∀ c ∈ s, a < c → c - a ∉ Q

/-- The occupied positions in the suffix must avoid each other and the positions blocked by
previous choices. -/
private def Compatible (Q B s : Finset ℕ) : Prop :=
  Separated Q s ∧ ∀ i ∈ s, i ∉ B

private instance (Q B s : Finset ℕ) : Decidable (Compatible Q B s) := by
  unfold Compatible Separated
  infer_instance

private def words (Q B : Finset ℕ) (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter (Compatible Q B)

private theorem mem_words {Q B : Finset ℕ} {n : ℕ} {s : Finset ℕ} :
    s ∈ words Q B n ↔ s ⊆ Finset.Icc 1 n ∧ Compatible Q B s := by
  simp only [words, Finset.mem_filter, Finset.mem_powerset]

private theorem total_eq_card_words (Q : Finset ℕ) (n : ℕ) :
    restrictedCombinationTotal Q n = (words Q ∅ n).card := by
  unfold restrictedCombinationTotal restrictedCombinationCount
  have hcard : (↑(words Q ∅ n) : Set (Finset ℕ)).MapsTo
      Finset.card (Finset.range (n + 1)) := by
    intro s hs
    have hle := Finset.card_le_card (mem_words.mp hs).1
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hcard]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ext s
  simp only [restrictedCombinations, Finset.mem_filter, Finset.mem_powersetCard, mem_words,
    Compatible, Finset.notMem_empty, Separated]
  tauto

/-- Drop the first position and decrease the remaining blocked positions by one. -/
private def advance (B : Finset ℕ) : Finset ℕ :=
  (B.filter (fun i => 1 < i)).image (· - 1)

private theorem mem_advance {B : Finset ℕ} {i : ℕ} :
    i ∈ advance B ↔ 0 < i ∧ i + 1 ∈ B := by
  simp only [advance, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨j, ⟨hj, hj'⟩, rfl⟩
    exact ⟨by omega, by rwa [show j - 1 + 1 = j by omega]⟩
  · rintro ⟨h, hi⟩
    exact ⟨i + 1, ⟨hi, by omega⟩, by omega⟩

/-- Taking the first position additionally blocks offsets in `Q` in the renumbered suffix. -/
private def next (Q B : Finset ℕ) (b : Bool) : Finset ℕ :=
  if b then advance B ∪ Q else advance B

private theorem separated_prepend {Q s : Finset ℕ} {b : Bool} (hs : 0 ∉ s) :
    Separated Q (prepend b s) ↔ Separated Q s ∧ (b = true → ∀ i ∈ s, i ∉ Q) := by
  have lift_mem {a : ℕ} (ha : a ∈ s) : a + 1 ∈ prepend b s :=
    mem_prepend.mpr (Or.inr ⟨a, ha, rfl⟩)
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a ha c hc hac
      rw [← show c + 1 - (a + 1) = c - a by omega]
      exact h (a + 1) (lift_mem ha) (c + 1) (lift_mem hc) (by omega)
    · intro hb i hi
      have hpos : 0 < i := Nat.pos_of_ne_zero (fun he => hs (he ▸ hi))
      simpa using h 1 ((one_mem_prepend hs).2 hb) (i + 1) (lift_mem hi) (by omega)
  · rintro ⟨h, hfirst⟩ a ha c hc hac
    rcases mem_prepend.mp ha with ⟨rfl, hb⟩ | ⟨i, hi, rfl⟩ <;>
      rcases mem_prepend.mp hc with ⟨rfl, _⟩ | ⟨j, hj, rfl⟩
    · omega
    · simpa using hfirst hb j hj
    · omega
    · rw [show j + 1 - (i + 1) = j - i by omega]
      exact h i hi j hj (by omega)

private theorem compatible_prepend {Q B s : Finset ℕ} {b : Bool} (hs : 0 ∉ s) :
    Compatible Q B (prepend b s) ↔ (b = true → 1 ∉ B) ∧ Compatible Q (next Q B b) s := by
  have blocked : (∀ i ∈ prepend b s, i ∉ B) ↔
      (b = true → 1 ∉ B) ∧ ∀ i ∈ s, i ∉ advance B := by
    constructor
    · intro h
      refine ⟨fun hb => h 1 ((one_mem_prepend hs).2 hb), ?_⟩
      intro i hi hm
      exact h (i + 1) (mem_prepend.mpr (Or.inr ⟨i, hi, rfl⟩)) (mem_advance.mp hm).2
    · rintro ⟨hfirst, h⟩ a ha
      rcases mem_prepend.mp ha with ⟨rfl, hb⟩ | ⟨i, hi, rfl⟩
      · exact hfirst hb
      · intro hm
        have hpos : 0 < i := Nat.pos_of_ne_zero (fun he => hs (he ▸ hi))
        exact h i hi (mem_advance.mpr ⟨hpos, hm⟩)
  simp only [Compatible, separated_prepend hs, blocked]
  cases b <;> simp [next, forall_and, and_assoc, and_left_comm, and_comm]

private theorem card_words_filter (Q B : Finset ℕ) (n : ℕ) (b : Bool) :
    ((words Q B (n + 1)).filter fun s => (1 ∈ s ↔ b = true)).card =
      if b = true → 1 ∉ B then (words Q (next Q B b) n).card else 0 := by
  apply card_filter_prepend b n _ _ (b = true → 1 ∉ B)
    (fun _ hs => (mem_words.mp hs).1) (fun _ ht => (mem_words.mp ht).1)
  intro s hs
  have h0 : 0 ∉ s := fun h => by simpa using (Finset.mem_Icc.mp (hs h)).1
  simp only [mem_words, prepend_subset hs, hs, true_and, compatible_prepend h0]

private theorem card_words_succ (Q B : Finset ℕ) (n : ℕ) :
    (words Q B (n + 1)).card = (words Q (advance B) n).card +
      if 1 ∉ B then (words Q (advance B ∪ Q) n).card else 0 := by
  have hfalse : ((words Q B (n + 1)).filter fun s => 1 ∉ s).card =
      (words Q (advance B) n).card := by
    simpa [next] using card_words_filter Q B n false
  have htrue : ((words Q B (n + 1)).filter fun s => 1 ∈ s).card =
      if 1 ∉ B then (words Q (advance B ∪ Q) n).card else 0 := by
    simpa [next] using card_words_filter Q B n true
  rw [← hfalse, ← htrue]
  simpa only [add_comm] using
    (Finset.card_filter_add_card_filter_not (s := words Q B (n + 1)) (fun s => 1 ∈ s)).symm

private theorem card_words_zero (Q B : Finset ℕ) : (words Q B 0).card = 1 := by
  have h : Compatible Q B ∅ := by simp [Compatible, Separated]
  simp [words, Finset.filter_singleton, h]

open PowerSeries in
private noncomputable def series (Q B : Finset ℕ) : PowerSeries ℤ :=
  mk fun n => ((words Q B n).card : ℤ)

open PowerSeries in
private theorem series_eq (Q B : Finset ℕ) :
    series Q B = 1 + X * (series Q (advance B) +
      if 1 ∉ B then series Q (advance B ∪ Q) else 0) := by
  ext n
  cases n with
  | zero => simp [series, card_words_zero]
  | succ n =>
    simp only [map_add, coeff_one, Nat.succ_ne_zero, ite_false, zero_add, coeff_succ_X_mul,
      series, coeff_mk, card_words_succ, Nat.cast_add]
    split <;> simp_all

open PowerSeries in
private theorem series_eq_of_free {Q B B₀ B₁ : Finset ℕ} (h : 1 ∉ B)
    (h₀ : advance B = B₀) (h₁ : advance B ∪ Q = B₁) :
    series Q B = 1 + X * (series Q B₀ + series Q B₁) := by
  rw [series_eq Q B, ite_eq_left h, h₁, h₀]

open PowerSeries in
private theorem series_eq_of_blocked {Q B B₀ : Finset ℕ} (h : 1 ∈ B) (h₀ : advance B = B₀) :
    series Q B = 1 + X * series Q B₀ := by
  rw [series_eq Q B, ite_eq_right (not_not_intro h), add_zero, h₀]

end RestrictedTransfer

namespace OneFive

-- The multipliers eliminate the ten nonempty blocked-position states.
private theorem transfer_elimination {R : Type*} [CommRing R]
    (x s0 s15 s4 s3 s135 s2 s125 s24 s1 s14 s13 : R)
    (h0 : s0 = 1 + x * (s0 + s15))
    (h15 : s15 = 1 + x * s4)
    (h4 : s4 = 1 + x * (s3 + s135))
    (h3 : s3 = 1 + x * (s2 + s125))
    (h135 : s135 = 1 + x * s24)
    (h2 : s2 = 1 + x * (s1 + s15))
    (h125 : s125 = 1 + x * s14)
    (h24 : s24 = 1 + x * (s13 + s135))
    (h1 : s1 = 1 + x * s0)
    (h14 : s14 = 1 + x * s3)
    (h13 : s13 = 1 + x * s2) :
    s0 * (1 - x ^ 2 - x ^ 3 - x ^ 4 + x ^ 5 - x ^ 6 - x ^ 7 - x ^ 8 - x ^ 10) =
      1 + 2 * x + 2 * x ^ 2 + 2 * x ^ 3 + 2 * x ^ 4 + 4 * x ^ 5 + 3 * x ^ 6 +
        2 * x ^ 7 + x ^ 8 + x ^ 9 := by
  linear_combination
    (1 + x - x ^ 3 - 2 * x ^ 4 - x ^ 5 - x ^ 6 - x ^ 7 - x ^ 8) * h0 +
    (x + x ^ 2 - x ^ 4 - x ^ 5) * h15 +
    (x ^ 2 + x ^ 3 - x ^ 5 - x ^ 6) * h4 + (x ^ 3 + x ^ 4) * h3 +
    (x ^ 3 + x ^ 4 + x ^ 5) * h135 + (x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8) * h2 +
    (x ^ 4 + x ^ 5) * h125 + (x ^ 4 + x ^ 5 + x ^ 6) * h24 +
    (x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9) * h1 + (x ^ 5 + x ^ 6) * h14 +
    (x ^ 5 + x ^ 6 + x ^ 7) * h13

end OneFive

open RestrictedTransfer OneFive in
/-- **Generating function for subsets avoiding differences 1 and 5.** Let $S^{\{1,5\}}_n$ be the
number of subsets of $\{1, \dots, n\}$ in which no two elements differ by $1$ or by $5$. Then,
in the ring $\mathbb{Z}[[x]]$ of formal power series,
$$\Bigl(\sum_{n \ge 0} S^{\{1,5\}}_n x^n\Bigr)
(1 - x^2 - x^3 - x^4 + x^5 - x^6 - x^7 - x^8 - x^{10}) =
1 + 2x + 2x^2 + 2x^3 + 2x^4 + 4x^5 + 3x^6 + 2x^7 + x^8 + x^9.$$

This is the paper's formula for $\sum_{n \ge 0} S^{\{1,5\}}_n x^n$ as a quotient of the two
polynomials, with the denominator cleared.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Proposition 10. -/
public theorem restrictedCombinationTotal_one_five_genFun :
    PowerSeries.mk (fun n => (restrictedCombinationTotal {1, 5} n : ℤ)) *
        (1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 - PowerSeries.X ^ 4 + PowerSeries.X ^ 5 -
          PowerSeries.X ^ 6 - PowerSeries.X ^ 7 - PowerSeries.X ^ 8 - PowerSeries.X ^ 10) =
      1 + 2 * PowerSeries.X + 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 +
        2 * PowerSeries.X ^ 4 + 4 * PowerSeries.X ^ 5 + 3 * PowerSeries.X ^ 6 +
        2 * PowerSeries.X ^ 7 + PowerSeries.X ^ 8 + PowerSeries.X ^ 9 := by
  let Q : Finset ℕ := {1, 5}
  let S := series Q
  have hS : PowerSeries.mk (fun n => (restrictedCombinationTotal Q n : ℤ)) = S ∅ := by
    simp_rw [total_eq_card_words]
    rfl
  change PowerSeries.mk (fun n => (restrictedCombinationTotal Q n : ℤ)) * _ = _
  rw [hS]
  -- Each equation comes from dropping a free or blocked first position.
  exact transfer_elimination PowerSeries.X (S ∅) (S {1, 5}) (S {4}) (S {3}) (S {1, 3, 5})
    (S {2}) (S {1, 2, 5}) (S {2, 4}) (S {1}) (S {1, 4}) (S {1, 3})
    (series_eq_of_free (Q := Q) (B := ∅) (B₀ := ∅) (B₁ := {1, 5})
      (by decide) (by decide) (by decide))
    (series_eq_of_blocked (Q := Q) (B := {1, 5}) (B₀ := {4}) (by decide) (by decide))
    (series_eq_of_free (Q := Q) (B := {4}) (B₀ := {3}) (B₁ := {1, 3, 5})
      (by decide) (by decide) (by decide))
    (series_eq_of_free (Q := Q) (B := {3}) (B₀ := {2}) (B₁ := {1, 2, 5})
      (by decide) (by decide) (by decide))
    (series_eq_of_blocked (Q := Q) (B := {1, 3, 5}) (B₀ := {2, 4}) (by decide) (by decide))
    (series_eq_of_free (Q := Q) (B := {2}) (B₀ := {1}) (B₁ := {1, 5})
      (by decide) (by decide) (by decide))
    (series_eq_of_blocked (Q := Q) (B := {1, 2, 5}) (B₀ := {1, 4}) (by decide) (by decide))
    (series_eq_of_free (Q := Q) (B := {2, 4}) (B₀ := {1, 3}) (B₁ := {1, 3, 5})
      (by decide) (by decide) (by decide))
    (series_eq_of_blocked (Q := Q) (B := {1}) (B₀ := ∅) (by decide) (by decide))
    (series_eq_of_blocked (Q := Q) (B := {1, 4}) (B₀ := {3}) (by decide) (by decide))
    (series_eq_of_blocked (Q := Q) (B := {1, 3}) (B₀ := {2}) (by decide) (by decide))

namespace OneSix

-- With A the transition matrix and D = ∑ dⱼ xʲ the denominator, the row of multipliers
-- has coefficients wⱼ = dⱼ e₀ + wⱼ₋₁ A, starting with w₋₁ = 0. The combination cancels
-- all nonempty states; the numerator is the sum of the multipliers.
private theorem transfer_elimination {R : Type*} [CommRing R]
    (x s0 s16 s5 s4 s146 s3 s136 s35 s2 s126 s25 s24 s1246 s1 s15 s14 s13 s135 : R)
    (h0 : s0 = 1 + x * (s0 + s16))
    (h16 : s16 = 1 + x * s5)
    (h5 : s5 = 1 + x * (s4 + s146))
    (h4 : s4 = 1 + x * (s3 + s136))
    (h146 : s146 = 1 + x * s35)
    (h3 : s3 = 1 + x * (s2 + s126))
    (h136 : s136 = 1 + x * s25)
    (h35 : s35 = 1 + x * (s24 + s1246))
    (h2 : s2 = 1 + x * (s1 + s16))
    (h126 : s126 = 1 + x * s15)
    (h25 : s25 = 1 + x * (s14 + s146))
    (h24 : s24 = 1 + x * (s13 + s136))
    (h1246 : s1246 = 1 + x * s135)
    (h1 : s1 = 1 + x * s0)
    (h15 : s15 = 1 + x * s4)
    (h14 : s14 = 1 + x * s3)
    (h13 : s13 = 1 + x * s2)
    (h135 : s135 = 1 + x * s24) :
    s0 * (1 - x - x ^ 4 - x ^ 5 + 2 * x ^ 6 - 4 * x ^ 7 + 2 * x ^ 8 - 2 * x ^ 10 +
      2 * x ^ 11 - 4 * x ^ 12 + 3 * x ^ 13 - x ^ 14 + 2 * x ^ 16 - x ^ 17 + x ^ 18) =
      1 + x + x ^ 2 + 2 * x ^ 3 + 2 * x ^ 4 + 2 * x ^ 5 + 5 * x ^ 6 + 3 * x ^ 8 + 2 * x ^ 9 -
        x ^ 10 + x ^ 11 - 4 * x ^ 12 - x ^ 13 - 2 * x ^ 14 - 2 * x ^ 15 - x ^ 17 := by
  linear_combination
    (1 - x ^ 4 - 2 * x ^ 5 - 3 * x ^ 7 - x ^ 8 - x ^ 10 + 2 * x ^ 11 -
      x ^ 12 + x ^ 13 + x ^ 14 + x ^ 16) * h0 +
    (x - x ^ 5 - x ^ 6 - 2 * x ^ 8 + x ^ 10 + x ^ 12) * h16 +
    (x ^ 2 - x ^ 6 - x ^ 7 - 2 * x ^ 9 + x ^ 11 + x ^ 13) * h5 +
    (x ^ 3 - x ^ 8 - x ^ 10 + x ^ 12 + x ^ 14) * h4 +
    (x ^ 3 + x ^ 6 - x ^ 7 - x ^ 10) * h146 +
    (x ^ 4 + x ^ 7) * h3 +
    (x ^ 4 + x ^ 6 + x ^ 8 - x ^ 10 - x ^ 12) * h136 +
    (x ^ 4 + x ^ 7 - x ^ 8 - x ^ 11) * h35 +
    (x ^ 5 + x ^ 7 + x ^ 8 + x ^ 9 + x ^ 10 - x ^ 11 + x ^ 12 - x ^ 13 - x ^ 14 - x ^ 16) * h2 +
    (x ^ 5 + x ^ 8) * h126 +
    (x ^ 5 + x ^ 7 + x ^ 9 - x ^ 11 - x ^ 13) * h25 +
    (x ^ 5 + x ^ 7 + x ^ 8 - x ^ 9 + x ^ 10 - x ^ 11 - x ^ 12 - x ^ 14) * h24 +
    (x ^ 5 + x ^ 8 - x ^ 9 - x ^ 12) * h1246 +
    (x ^ 6 + x ^ 8 + x ^ 9 + x ^ 10 + x ^ 11 - x ^ 12 + x ^ 13 - x ^ 14 - x ^ 15 - x ^ 17) * h1 +
    (x ^ 6 + x ^ 9) * h15 +
    (x ^ 6 + x ^ 8 + x ^ 10 - x ^ 12 - x ^ 14) * h14 +
    (x ^ 6 + x ^ 8 + x ^ 9 - x ^ 10 + x ^ 11 - x ^ 12 - x ^ 13 - x ^ 15) * h13 +
    (x ^ 6 + x ^ 9 - x ^ 10 - x ^ 13) * h135

end OneSix

open RestrictedTransfer OneSix in
/-- **Generating function for subsets avoiding differences 1 and 6.** Let $S^{\{1,6\}}_n$ be the
number of subsets of $\{1, \dots, n\}$ in which no two elements differ by $1$ or by $6$. Then,
in the ring $\mathbb{Z}[[x]]$ of formal power series,
$$\Bigl(\sum_{n \ge 0} S^{\{1,6\}}_n x^n\Bigr)
(1 - x - x^4 - x^5 + 2x^6 - 4x^7 + 2x^8 - 2x^{10} + 2x^{11} - 4x^{12} + 3x^{13} - x^{14} +
2x^{16} - x^{17} + x^{18}) =
1 + x + x^2 + 2x^3 + 2x^4 + 2x^5 + 5x^6 + 3x^8 + 2x^9 - x^{10} + x^{11} - 4x^{12} - x^{13} -
2x^{14} - 2x^{15} - x^{17}.$$

This is the paper's formula for $\sum_{n \ge 0} S^{\{1,6\}}_n x^n$ as a quotient of a polynomial
of degree $17$ by a polynomial of degree $18$, with the denominator cleared.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Proposition 11. -/
public theorem restrictedCombinationTotal_one_six_genFun :
    PowerSeries.mk (fun n => (restrictedCombinationTotal {1, 6} n : ℤ)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 4 - PowerSeries.X ^ 5 + 2 * PowerSeries.X ^ 6 -
          4 * PowerSeries.X ^ 7 + 2 * PowerSeries.X ^ 8 - 2 * PowerSeries.X ^ 10 +
          2 * PowerSeries.X ^ 11 - 4 * PowerSeries.X ^ 12 + 3 * PowerSeries.X ^ 13 -
          PowerSeries.X ^ 14 + 2 * PowerSeries.X ^ 16 - PowerSeries.X ^ 17 +
          PowerSeries.X ^ 18) =
      1 + PowerSeries.X + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 4 +
        2 * PowerSeries.X ^ 5 + 5 * PowerSeries.X ^ 6 + 3 * PowerSeries.X ^ 8 +
        2 * PowerSeries.X ^ 9 - PowerSeries.X ^ 10 + PowerSeries.X ^ 11 -
        4 * PowerSeries.X ^ 12 - PowerSeries.X ^ 13 - 2 * PowerSeries.X ^ 14 -
        2 * PowerSeries.X ^ 15 - PowerSeries.X ^ 17 := by
  let Q : Finset ℕ := {1, 6}
  let S := series Q
  have hS : PowerSeries.mk (fun n => (restrictedCombinationTotal Q n : ℤ)) = S ∅ := by
    simp_rw [total_eq_card_words]
    rfl
  change PowerSeries.mk (fun n => (restrictedCombinationTotal Q n : ℤ)) * _ = _
  rw [hS]
  -- Each equation comes from dropping a free or blocked first position.
  exact transfer_elimination PowerSeries.X
    (S ∅) (S {1, 6}) (S {5}) (S {4}) (S {1, 4, 6}) (S {3}) (S {1, 3, 6}) (S {3, 5})
    (S {2}) (S {1, 2, 6}) (S {2, 5}) (S {2, 4}) (S {1, 2, 4, 6}) (S {1}) (S {1, 5})
    (S {1, 4}) (S {1, 3}) (S {1, 3, 5})
    (series_eq_of_free (Q := Q) (B := ∅) (B₀ := ∅) (B₁ := {1, 6})
      (by decide) (by decide) (by decide))
    (series_eq_of_blocked (Q := Q) (B := {1, 6}) (B₀ := {5}) (by decide) (by decide))
    (series_eq_of_free (Q := Q) (B := {5}) (B₀ := {4}) (B₁ := {1, 4, 6})
      (by decide) (by decide) (by decide))
    (series_eq_of_free (Q := Q) (B := {4}) (B₀ := {3}) (B₁ := {1, 3, 6})
      (by decide) (by decide) (by decide))
    (series_eq_of_blocked (Q := Q) (B := {1, 4, 6}) (B₀ := {3, 5}) (by decide) (by decide))
    (series_eq_of_free (Q := Q) (B := {3}) (B₀ := {2}) (B₁ := {1, 2, 6})
      (by decide) (by decide) (by decide))
    (series_eq_of_blocked (Q := Q) (B := {1, 3, 6}) (B₀ := {2, 5}) (by decide) (by decide))
    (series_eq_of_free (Q := Q) (B := {3, 5}) (B₀ := {2, 4}) (B₁ := {1, 2, 4, 6})
      (by decide) (by decide) (by decide))
    (series_eq_of_free (Q := Q) (B := {2}) (B₀ := {1}) (B₁ := {1, 6})
      (by decide) (by decide) (by decide))
    (series_eq_of_blocked (Q := Q) (B := {1, 2, 6}) (B₀ := {1, 5}) (by decide) (by decide))
    (series_eq_of_free (Q := Q) (B := {2, 5}) (B₀ := {1, 4}) (B₁ := {1, 4, 6})
      (by decide) (by decide) (by decide))
    (series_eq_of_free (Q := Q) (B := {2, 4}) (B₀ := {1, 3}) (B₁ := {1, 3, 6})
      (by decide) (by decide) (by decide))
    (series_eq_of_blocked (Q := Q) (B := {1, 2, 4, 6}) (B₀ := {1, 3, 5})
      (by decide) (by decide))
    (series_eq_of_blocked (Q := Q) (B := {1}) (B₀ := ∅) (by decide) (by decide))
    (series_eq_of_blocked (Q := Q) (B := {1, 5}) (B₀ := {4}) (by decide) (by decide))
    (series_eq_of_blocked (Q := Q) (B := {1, 4}) (B₀ := {3}) (by decide) (by decide))
    (series_eq_of_blocked (Q := Q) (B := {1, 3}) (B₀ := {2}) (by decide) (by decide))
    (series_eq_of_blocked (Q := Q) (B := {1, 3, 5}) (B₀ := {2, 4}) (by decide) (by decide))

namespace GapComposition

open Finset
open scoped Pointwise

-- Positions are one-based; a selected position must leave room for its final `q` cells.
private def Valid (p q m : ℕ) (s : Finset ℕ) : Prop :=
  (∀ x ∈ s, 0 < x ∧ x + q ≤ m) ∧
    ∀ a ∈ s, ∀ b ∈ s, a < b → b - a = p ∨ q < b - a

private def Part (p q b : ℕ) : Prop := b = 1 ∨ ∃ j : ℕ, b = q + 1 + j * p

private def run (p j : ℕ) : Finset ℕ :=
  (range (j + 1)).image fun i => 1 + i * p

private theorem mem_run {p j x : ℕ} : x ∈ run p j ↔ ∃ i ≤ j, x = 1 + i * p := by
  simp only [run, mem_image, mem_range, Nat.lt_succ_iff, eq_comm]

private def hits (p q b : ℕ) : Finset ℕ :=
  if b = 1 then ∅ else run p ((b - (q + 1)) / p)

private theorem hits_one (p q : ℕ) : hits p q 1 = ∅ := by simp [hits]

private theorem hits_run {p q j : ℕ} (hp : 0 < p) (hq : 0 < q) :
    hits p q (q + 1 + j * p) = run p j := by
  rw [hits, ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hp]

private theorem run_valid {p q j : ℕ} (hqp : q < 2 * p) :
    Valid p q (q + 1 + j * p) (run p j) := by
  constructor
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_run.mp hx
    have hmul := Nat.mul_le_mul_right p hi
    omega
  · intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := mem_run.mp ha
    obtain ⟨k, _, rfl⟩ := mem_run.mp hb
    have hik : i < k := by
      by_contra! h
      have hmul := Nat.mul_le_mul_right p h
      omega
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hik) with h | h
    · subst k
      left
      rw [Nat.succ_mul]
      omega
    · right
      have hmul := Nat.mul_le_mul_right p (show i + 2 ≤ k by omega)
      rw [Nat.add_mul] at hmul
      omega

private def suffix (b : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (s.filter (b < ·)).image (· - b)

private theorem mem_suffix {b x : ℕ} {s : Finset ℕ} :
    x ∈ suffix b s ↔ 0 < x ∧ b + x ∈ s := by
  simp only [suffix, mem_image, mem_filter]
  constructor
  · rintro ⟨y, ⟨hy, hyb⟩, rfl⟩
    exact ⟨by omega, by rwa [Nat.add_sub_of_le (by omega)]⟩
  · rintro ⟨hx, hm⟩
    exact ⟨b + x, ⟨hm, by omega⟩, by omega⟩

private theorem valid_suffix {p q m b : ℕ} {s : Finset ℕ} (hs : Valid p q m s) :
    Valid p q (m - b) (suffix b s) := by
  constructor
  · intro x hx
    obtain ⟨hpos, hx⟩ := mem_suffix.mp hx
    have h := (hs.1 _ hx).2
    exact ⟨hpos, by omega⟩
  · intro x hx y hy hxy
    have h := hs.2 _ (mem_suffix.mp hx).2 _ (mem_suffix.mp hy).2 (by omega)
    simpa only [Nat.add_sub_add_left] using h

private theorem valid_append {p q b m : ℕ} {s t : Finset ℕ}
    (hs : Valid p q b s) (ht : Valid p q m t) : Valid p q (b + m) (s ∪ (({b} : Finset ℕ) + t)) := by
  constructor
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨hp, hb⟩ := hs.1 _ hx
      exact ⟨hp, by omega⟩
    · simp only [mem_add, mem_singleton, exists_eq_left] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨hp, hb⟩ := ht.1 _ hy
      exact ⟨by omega, by omega⟩
  · intro x hx y hy hxy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hs.2 _ hx _ hy hxy
    · simp only [mem_add, mem_singleton, exists_eq_left] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      have h := (hs.1 _ hx).2
      have h' := (ht.1 _ hz).1
      exact Or.inr (by omega)
    · simp only [mem_add, mem_singleton, exists_eq_left] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      have h := (hs.1 _ hy).2
      omega
    · simp only [mem_add, mem_singleton, exists_eq_left] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      simp only [mem_add, mem_singleton, exists_eq_left] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      simpa only [Nat.add_sub_add_left] using ht.2 a ha c hc (by omega)

private def decode (p q : ℕ) : List ℕ → Finset ℕ
  | [] => ∅
  | b :: l => hits p q b ∪ (({b} : Finset ℕ) + (decode p q l))

private theorem decode_valid {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hqp : q < 2 * p)
    (l : List ℕ) (hl : ∀ b ∈ l, Part p q b) : Valid p q l.sum (decode p q l) := by
  induction l with
  | nil => simp [Valid, decode]
  | cons b l ih =>
    rw [decode, List.sum_cons]
    refine valid_append ?_ (ih fun a ha => hl a (List.mem_cons_of_mem _ ha))
    rcases hl b List.mem_cons_self with rfl | ⟨j, rfl⟩
    · simp [hits_one, Valid]
    · rw [hits_run hp hq]
      exact run_valid hqp

private theorem suffix_union_shift {p q b m : ℕ} {s t : Finset ℕ}
    (hs : Valid p q b s) (ht : Valid p q m t) : suffix b (s ∪ (({b} : Finset ℕ) + t)) = t := by
  ext x
  rw [mem_suffix, mem_union]
  constructor
  · rintro ⟨hx, hm | hm⟩
    · have h := (hs.1 _ hm).2
      omega
    · simp only [mem_add, mem_singleton, exists_eq_left] at hm
      obtain ⟨y, hy, he⟩ := hm
      rwa [show x = y by omega]
  · intro hx
    exact ⟨(ht.1 _ hx).1, Or.inr (mem_add.mpr ⟨b, mem_singleton_self _, x, hx, rfl⟩)⟩

private theorem one_notMem_shift {p q b m : ℕ} {s : Finset ℕ} (hb : 0 < b)
    (hs : Valid p q m s) : 1 ∉ (({b} : Finset ℕ) + s) := by
  intro h
  simp only [mem_add, mem_singleton, exists_eq_left] at h
  obtain ⟨y, hy, he⟩ := h
  have hh := (hs.1 _ hy).1
  omega

-- At a common left boundary the first part is determined by the positions: `1` observes no
-- position there, and two distinct run lengths disagree at the first missing step of size `p`.
private theorem first_part_unique {p q b c m m' : ℕ} (hp : 0 < p) (hpq : p < q)
    {s t : Finset ℕ} (hb : Part p q b) (hc : Part p q c)
    (hs : Valid p q m s) (ht : Valid p q m' t)
    (he : hits p q b ∪ (({b} : Finset ℕ) + s) = hits p q c ∪ (({c} : Finset ℕ) + t)) : b = c := by
  have hq : 0 < q := by omega
  have unitNot (u : Finset ℕ) (hm : ∃ m, Valid p q m u) :
      1 ∉ hits p q 1 ∪ (({1} : Finset ℕ) + u) := by
    obtain ⟨m, hu⟩ := hm
    simpa only [hits_one, empty_union] using one_notMem_shift (by decide : 0 < 1) hu
  have runYes (u : Finset ℕ) (j : ℕ) :
      1 ∈ hits p q (q + 1 + j * p) ∪ (({q + 1 + j * p} : Finset ℕ) + u) :=
    mem_union_left _ (by rw [hits_run hp hq]; exact mem_run.mpr ⟨0, by omega, by simp⟩)
  have different {i j : ℕ} (hij : i < j) {u v : Finset ℕ} {n : ℕ} (hu : Valid p q n u) :
      hits p q (q + 1 + i * p) ∪ (({q + 1 + i * p} : Finset ℕ) + u) ≠
        hits p q (q + 1 + j * p) ∪ (({q + 1 + j * p} : Finset ℕ) + v) := by
    intro he
    have hm : 1 + (i + 1) * p ∈ run p j := mem_run.mpr ⟨i + 1, by omega, rfl⟩
    rw [hits_run hp hq, hits_run hp hq] at he
    have hx := mem_union.mp (he ▸ (mem_union_left (({q + 1 + j * p} : Finset ℕ) + v) hm) :
      1 + (i + 1) * p ∈ run p i ∪ (({q + 1 + i * p} : Finset ℕ) + u))
    rcases hx with hx | hx
    · obtain ⟨k, hk, hkp⟩ := mem_run.mp hx
      have hmul := Nat.mul_le_mul_right p hk
      rw [Nat.add_mul] at hkp
      omega
    · simp only [mem_add, mem_singleton, exists_eq_left] at hx
      obtain ⟨y, hy, hey⟩ := hx
      have hy₀ := (hu.1 _ hy).1
      rw [Nat.add_mul] at hey
      omega
  rcases hb with rfl | ⟨i, rfl⟩ <;> rcases hc with rfl | ⟨j, rfl⟩
  · rfl
  · exact (unitNot s ⟨m, hs⟩ (he.symm ▸ runYes t j)).elim
  · exact (unitNot t ⟨m', ht⟩ (he ▸ runYes s i)).elim
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact (different hij hs he).elim
    · rfl
    · exact (different hji ht he.symm).elim

private theorem decode_inj {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hqp : q < 2 * p)
    (l l' : List ℕ) (hl : ∀ b ∈ l, Part p q b) (hl' : ∀ b ∈ l', Part p q b)
    (hsum : l.sum = l'.sum) (he : decode p q l = decode p q l') : l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons b l' =>
      have hb := hl' b List.mem_cons_self
      simp only [List.sum_nil, List.sum_cons] at hsum
      rcases hb with rfl | ⟨j, rfl⟩ <;> omega
  | cons b l ih =>
    cases l' with
    | nil =>
      have hb := hl b List.mem_cons_self
      simp only [List.sum_nil, List.sum_cons] at hsum
      rcases hb with rfl | ⟨j, rfl⟩ <;> omega
    | cons c l' =>
      have hn : 0 < q := by omega
      have htl := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have htl' := fun x hx => hl' x (List.mem_cons_of_mem _ hx)
      have hv := decode_valid hp hn hqp l htl
      have hv' := decode_valid hp hn hqp l' htl'
      simp only [decode] at he
      have hbc := first_part_unique hp hpq (hl b List.mem_cons_self) (hl' c List.mem_cons_self)
        hv hv' he
      subst c
      have hh : Valid p q b (hits p q b) := by
        rcases hl b List.mem_cons_self with rfl | ⟨i, rfl⟩
        · simp [hits_one, Valid]
        · rw [hits_run hp hn]
          exact run_valid hqp
      have he' := congrArg (suffix b) he
      rw [suffix_union_shift hh hv, suffix_union_shift hh hv'] at he'
      simp only [List.sum_cons, Nat.add_right_inj] at hsum
      rw [ih l' htl htl' hsum he']

-- Find the first missing multiple. The pairwise condition excludes all off-grid positions
-- until the end of the run and its final `q` cells.
private theorem run_prefix {p q m : ℕ} (hp : 0 < p) (hpq : p < q)
    {s : Finset ℕ} (hs : Valid p q m s) (h₁ : 1 ∈ s) :
    ∃ j : ℕ, run p j ⊆ s ∧ (∀ x ∈ s, x ∈ run p j ∨ q + 1 + j * p < x) ∧
      q + 1 + j * p ≤ m := by
  have hex : ∃ i : ℕ, 1 + (i + 1) * p ∉ s := by
    refine ⟨m, ?_⟩
    intro hm
    have h := (hs.1 _ hm).2
    have hmul : m + 1 ≤ (m + 1) * p := Nat.le_mul_of_pos_right _ hp
    omega
  let j := Nat.find hex
  have hnone : 1 + (j + 1) * p ∉ s := Nat.find_spec hex
  have hsub : run p j ⊆ s := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_run.mp hx
    cases i with
    | zero => simpa only [Nat.zero_mul, add_zero] using h₁
    | succ i => exact not_not.mp (Nat.find_min hex (show i < j by omega))
  have hj : 1 + j * p ∈ s := hsub (mem_run.mpr ⟨j, le_rfl, rfl⟩)
  refine ⟨j, hsub, ?_, by have := (hs.1 _ hj).2; omega⟩
  intro x hx
  by_cases hbig : 1 + j * p < x
  · right
    rcases hs.2 _ hj _ hx hbig with hg | hg
    · have he : x = 1 + (j + 1) * p := by rw [Nat.add_mul]; omega
      exact (hnone (he ▸ hx)).elim
    · omega
  · left
    let i := (x - 1) / p
    have hxpos := (hs.1 _ hx).1
    have hd : i * p + (x - 1) % p = x - 1 := Nat.div_add_mod' _ _
    have hmod : (x - 1) % p < p := Nat.mod_lt _ hp
    have hi : i ≤ j := Nat.le_of_mul_le_mul_right (by omega) hp
    have hmm : 1 + i * p ∈ s := hsub (mem_run.mpr ⟨i, hi, rfl⟩)
    refine mem_run.mpr ⟨i, hi, ?_⟩
    by_contra hne
    rcases hs.2 _ hmm _ hx (by omega) with hg | hg <;> omega

private theorem split_at {b : ℕ} {s t : Finset ℕ} (hsub : t ⊆ s) (hcover : ∀ x ∈ s, x ∈ t ∨ b < x) :
    t ∪ (({b} : Finset ℕ) + (suffix b s)) = s := by
  ext x
  simp only [mem_union, mem_add, mem_singleton, exists_eq_left]
  constructor
  · rintro (hx | ⟨y, hy, rfl⟩)
    · exact hsub hx
    · exact (mem_suffix.mp hy).2
  · intro hx
    rcases hcover x hx with hx | hx'
    · exact Or.inl hx
    · exact Or.inr ⟨x - b, mem_suffix.mpr ⟨by omega, by rwa [show b + (x - b) = x by omega]⟩,
        by omega⟩

private theorem decode_surj {p q : ℕ} (hp : 0 < p) (hpq : p < q) (m : ℕ) (s : Finset ℕ)
    (hs : Valid p q m s) : ∃ l : List ℕ, l.sum = m ∧ (∀ b ∈ l, Part p q b) ∧ decode p q l = s := by
  induction m using Nat.strong_induction_on generalizing s with
  | ind m ih =>
    by_cases hm : m = 0
    · refine ⟨[], hm.symm, by simp, ?_⟩
      symm
      exact eq_empty_iff_forall_notMem.mpr fun x hx => by have hh := hs.1 x hx; omega
    have hpart : ∃ b, 0 < b ∧ b ≤ m ∧ Part p q b ∧ hits p q b ⊆ s ∧
        (∀ x ∈ s, x ∈ hits p q b ∨ b < x) := by
      by_cases h : 1 ∈ s
      · obtain ⟨j, hj, hc, hb⟩ := run_prefix hp hpq hs h
        refine ⟨q + 1 + j * p, by omega, hb, Or.inr ⟨j, rfl⟩, ?_⟩
        rw [hits_run hp (by omega)]
        exact ⟨hj, hc⟩
      · refine ⟨1, by decide, by omega, Or.inl rfl, ?_, fun x hx => Or.inr ?_⟩
        · simp [hits_one]
        · have hh := (hs.1 _ hx).1
          by_contra! hc
          exact h (show x = 1 by omega ▸ hx)
    obtain ⟨b, hb, hbm, hallow, hsub, hcover⟩ := hpart
    obtain ⟨l, hl, hparts, he⟩ := ih (m - b) (by omega) (suffix b s) (valid_suffix hs)
    refine ⟨b :: l, by rw [List.sum_cons, hl]; omega, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hallow
      · exact hparts _ hx
    · rw [decode, he]
      exact split_at hsub hcover

private theorem part_iff (p q b : ℕ) :
    Part p q b ↔ b = 1 ∨ (q + 1 ≤ b ∧ p ∣ b - (q + 1)) := by
  unfold Part
  apply or_congr_right
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨by omega, ⟨j, by rw [Nat.add_sub_cancel_left, mul_comm]⟩⟩
  · rintro ⟨hle, j, hj⟩
    refine ⟨j, ?_⟩
    rw [mul_comm p j] at hj
    omega

private noncomputable def compositionEquiv {p q : ℕ} (hpq : p < q) (hqp : q < 2 * p) (m : ℕ) :
    {c : Composition m // ∀ b ∈ c.blocks, b = 1 ∨ (q + 1 ≤ b ∧ p ∣ b - (q + 1))} ≃
      {s : Finset ℕ // Valid p q m s} := by
  have hp : 0 < p := by omega
  have hq : 0 < q := by omega
  have allowed (c : {c : Composition m // ∀ b ∈ c.blocks,
      b = 1 ∨ (q + 1 ≤ b ∧ p ∣ b - (q + 1))}) (b : ℕ) (hb : b ∈ c.val.blocks) : Part p q b :=
    (part_iff p q b).mpr (c.property b hb)
  refine Equiv.ofBijective (fun c => ⟨decode p q c.val.blocks, ?_⟩) ?_
  · simpa only [Composition.blocks_sum] using decode_valid hp hq hqp c.val.blocks (allowed c)
  · constructor
    · intro c d h
      apply Subtype.ext
      apply Composition.ext
      exact decode_inj hp hpq hqp c.val.blocks d.val.blocks (allowed c) (allowed d)
        (c.val.blocks_sum.trans d.val.blocks_sum.symm) (congrArg Subtype.val h)
    · intro s
      obtain ⟨l, hsum, hparts, hs⟩ := decode_surj hp hpq m s.val s.property
      have hpos {b : ℕ} (hb : b ∈ l) : 0 < b := by
        rcases hparts b hb with rfl | ⟨j, rfl⟩ <;> omega
      exact ⟨⟨⟨l, hpos, hsum⟩, fun b hb => (part_iff p q b).mp (hparts b hb)⟩, Subtype.ext hs⟩

private theorem mem_card_filter_iff_valid (p q n : ℕ) (s : Finset ℕ) :
    s ∈ (Icc 1 n).powerset.filter
      (fun t => ∀ a ∈ t, ∀ b ∈ t, a < b → b - a ∉ (Icc 1 q).erase p) ↔
      Valid p q (n + q) s := by
  have hg (a b : ℕ) (h : a < b) : b - a ∉ (Icc 1 q).erase p ↔ b - a = p ∨ q < b - a := by
    simp only [mem_erase, mem_Icc]
    omega
  simp only [mem_filter, mem_powerset, Valid]
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨fun x hx => ?_, fun a ha b hb hab => (hg a b hab).mp (h a ha b hb hab)⟩
    obtain ⟨_, _⟩ := mem_Icc.mp (hs hx)
    omega
  · rintro ⟨hs, h⟩
    refine ⟨fun x hx => mem_Icc.mpr ?_, fun a ha b hb hab => (hg a b hab).mpr (h a ha b hb hab)⟩
    obtain ⟨_, _⟩ := hs x hx
    omega

end GapComposition

/-- **Combinations avoiding an interval of differences with one value removed.** Let $p$, $q$
and $n$ be natural numbers with $p < q < 2p$, let $Q = \{1, \dots, q\} \setminus \{p\}$, and let
$S^Q_n$ be the number of subsets of $\{1, \dots, n\}$ in which no two elements differ by an
element of $Q$. Then $S^Q_n$ is the number of compositions of $n + q$ in which every part is
either $1$ or of the form $q + 1 + jp$ for some integer $j \ge 0$.

Source: Michael A. Allen, *Connections Between Combinations Without Specified Separations and
Strongly Restricted Permutations, Compositions, and Bit Strings*, Journal of Integer
Sequences 28 (2025), Article 25.3.7, Theorem 19. -/
public theorem restrictedCombinationTotal_Icc_erase_eq_card_compositions
    (p q n : ℕ) (hpq : p < q) (hqp : q < 2 * p) :
    restrictedCombinationTotal ((Finset.Icc 1 q).erase p) n =
      Nat.card {c : Composition (n + q) //
        ∀ b ∈ c.blocks, b = 1 ∨ (q + 1 ≤ b ∧ p ∣ b - (q + 1))} := by
  rw [restrictedCombinationTotal_eq_card_filter, ← Nat.subtype_card _
    (GapComposition.mem_card_filter_iff_valid p q n)]
  exact Nat.card_congr (GapComposition.compositionEquiv hpq hqp (n + q)).symm

end MetaMathlibExt
