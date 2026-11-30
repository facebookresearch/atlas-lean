/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Coeff
public import MathlibExt.Combinatorics.Enumerative.ArndtCompositions

/-!
# The restricted Arndt generating function

Splitting off the first two parts of a tuple leaves another Arndt composition. Grouping by
both weights counts each descending allowed pair separately, even at the same total weight.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Generating function of Arndt compositions with parts in a set.** An Arndt composition is a
finite sequence $(\sigma_1, \dots, \sigma_k)$ of positive integers such that
$\sigma_{2i-1} > \sigma_{2i}$ for every $i$ with $2i \le k$. For a set $S$ of natural numbers, let
$a_S(n, k)$ be the number of Arndt compositions of $n$ with $k$ parts, all in $S$. The bivariate
generating function of these compositions, by weight ($x$) and number of parts ($y$), is the power
series $A_S(x, y) = \sum_{n \ge 0} \left(\sum_{k=0}^{n} a_S(n, k)\, y^k\right) x^n$ in
$\mathbb{Z}[y][[x]]$.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Section 2. -/
noncomputable def arndtGF (S : ℕ → Prop) [DecidablePred S] : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), (arndtCompositionCount S n k : Polynomial ℤ) * Polynomial.X ^ k

/-- **Coefficients of the generating function of Arndt compositions.** For a set $S$ of natural
numbers and every $n \ge 0$, the coefficient of $x^n$ in the generating function $A_S(x, y)$ of
Arndt compositions with parts in $S$ is the polynomial $\sum_{k=0}^{n} a_S(n, k)\, y^k$ in
$\mathbb{Z}[y]$, where $a_S(n, k)$ is the number of Arndt compositions of $n$ with $k$ parts, all
in $S$.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Section 2. -/
theorem coeff_arndtGF (S : ℕ → Prop) [DecidablePred S] (n : ℕ) :
    PowerSeries.coeff n (arndtGF S) =
      ∑ k ∈ Finset.range (n + 1),
        (arndtCompositionCount S n k : Polynomial ℤ) * Polynomial.X ^ k := by
  simp [arndtGF]

namespace RestrictedArndt

open Finset

variable (S : ℕ → Prop) [DecidablePred S]

private abbrev valid {k : ℕ} (c : Fin k → ℕ) :=
  (∀ i, 0 < c i ∧ S (c i)) ∧
    ∀ i j : Fin k, (i : ℕ) % 2 = 0 → (j : ℕ) = i + 1 → c j < c i

private abbrev tuples (n k : ℕ) := (Nat.antidiagonalTuple k n).filter (valid S)

private abbrev pairs (s : ℕ) :=
  ((range s) ×ˢ (range s)).filter fun ij => ij.2 < ij.1 ∧ S ij.1 ∧ S ij.2 ∧ ij.1 + ij.2 = s

-- The index shift by two follows the leading-pair proof in `ArndtCompositions`; here both
-- head entries and every entry of the tail must also satisfy the same predicate S.
omit [DecidablePred S] in
private lemma valid_cons {k a b : ℕ} {c : Fin k → ℕ} :
    valid S (Fin.cons a (Fin.cons b c)) ↔
      (0 < b ∧ b < a ∧ S a ∧ S b) ∧ valid S c := by
  constructor
  · rintro ⟨hp, hd⟩
    refine ⟨⟨(hp (Fin.succ 0)).1, hd 0 (Fin.succ 0) rfl rfl, (hp 0).2,
      (hp (Fin.succ 0)).2⟩, fun i ↦ hp i.succ.succ, ?_⟩
    intro i j hi hj
    apply hd i.succ.succ j.succ.succ <;> simp only [Fin.val_succ] <;> omega
  · rintro ⟨⟨hb, hba, haS, hbS⟩, hp, hd⟩
    constructor
    · intro i
      refine Fin.cases ⟨hb.trans hba, haS⟩ (fun i ↦ ?_) i
      exact Fin.cases ⟨hb, hbS⟩ hp i
    · intro i
      refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
      · intro j _ hj
        have : j = Fin.succ 0 := Fin.ext (by simpa using hj)
        simpa [this] using hba
      · simp
      · intro j
        refine Fin.cases (by simp) (fun j ↦ Fin.cases (by simp) (fun j ↦ ?_) j) j
        intro hi hj
        exact hd i j (by simp only [Fin.val_succ] at hi; omega)
          (by simp only [Fin.val_succ] at hj; omega)

private lemma mem_pairs {s a b : ℕ} :
    (a, b) ∈ pairs S s ↔ 0 < b ∧ b < a ∧ S a ∧ S b ∧ a + b = s := by
  simp only [pairs, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨ha, _⟩, hba, haS, hbS, rfl⟩
    exact ⟨by omega, hba, haS, hbS, rfl⟩
  · rintro ⟨hb, hba, haS, hbS, rfl⟩
    exact ⟨⟨by omega, by omega⟩, hba, haS, hbS, rfl⟩

-- Fix the pair weight and tail weight before choosing either tuple. This counts every pair
-- in the fiber, not just those weights for which a pair exists.
private lemma count_pair (n k : ℕ) :
    arndtCompositionCount S n (k + 2) =
      ∑ p ∈ antidiagonal n, (pairs S p.1).card * arndtCompositionCount S p.2 k := by
  let pieces := (antidiagonal n).sigma fun p ↦ pairs S p.1 ×ˢ tuples S p.2 k
  let join (z : Σ _ : ℕ × ℕ, (ℕ × ℕ) × (Fin k → ℕ)) : Fin (k + 2) → ℕ :=
    Fin.cons z.2.1.1 (Fin.cons z.2.1.2 z.2.2)
  let split (c : Fin (k + 2) → ℕ) : Σ _ : ℕ × ℕ, (ℕ × ℕ) × (Fin k → ℕ) :=
    ⟨(c 0 + c (Fin.succ 0), ∑ i : Fin k, c i.succ.succ),
      (c 0, c (Fin.succ 0)), fun i ↦ c i.succ.succ⟩
  have mem_pieces (s t a b : ℕ) (c : Fin k → ℕ) :
      ⟨(s, t), (a, b), c⟩ ∈ pieces ↔
        s + t = n ∧ (0 < b ∧ b < a ∧ S a ∧ S b ∧ a + b = s) ∧ (∑ i, c i) = t ∧ valid S c := by
    simp only [pieces, mem_sigma, mem_product, mem_antidiagonal]
    rw [mem_pairs]
    simp only [tuples, mem_filter, Nat.mem_antidiagonalTuple]
  change (tuples S n (k + 2)).card = _
  have hc : pieces.card = _ := card_sigma ..
  simp only [card_product] at hc
  rw [← show pieces.card = ∑ p ∈ antidiagonal n,
    (pairs S p.1).card * arndtCompositionCount S p.2 k from hc]
  symm
  apply card_nbij' join split
  · rintro ⟨⟨s, t⟩, ⟨a, b⟩, c⟩ hz
    obtain ⟨hst, ⟨hb, hba, haS, hbS, rfl⟩, ht, hv⟩ := (mem_pieces _ _ _ _ _).mp hz
    exact mem_filter.mpr ⟨Nat.mem_antidiagonalTuple.mpr (by simp [join, Fin.sum_cons, ht, ← hst,
      Nat.add_assoc]), (valid_cons S).mpr ⟨⟨hb, hba, haS, hbS⟩, hv⟩⟩
  · intro c hc
    obtain ⟨hs, hp, hd⟩ := mem_filter.mp hc
    rw [Nat.mem_antidiagonalTuple, Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
    apply (mem_pieces _ _ _ _ _).mpr
    refine ⟨by simpa only [add_assoc] using hs, ⟨(hp _).1, hd 0 (Fin.succ 0) rfl rfl,
      (hp _).2, (hp _).2, rfl⟩, rfl, fun i ↦ hp i.succ.succ, ?_⟩
    intro i j hi hj
    exact hd i.succ.succ j.succ.succ (by simp; omega) (by simp; omega)
  · rintro ⟨⟨s, t⟩, ⟨a, b⟩, c⟩ hz
    obtain ⟨_, ⟨_, _, _, _, rfl⟩, rfl, _⟩ := (mem_pieces _ _ _ _ _).mp hz
    simp [split, join]
  · intro c _
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i

private lemma count_eq_zero_of_lt {n k : ℕ} (h : n < k) : arndtCompositionCount S n k = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨hs, hp, _⟩ := mem_filter.mp hc
  rw [Nat.mem_antidiagonalTuple] at hs
  have hk : (∑ _ : Fin k, 1) ≤ ∑ i, c i := sum_le_sum fun i _ ↦ (hp i).1
  simp [hs] at hk
  omega

-- Both coefficients can be read at arbitrary indices: positivity makes lengths above n vanish.
private lemma coeff_coeff (n k : ℕ) :
    (PowerSeries.coeff n (arndtGF S)).coeff k = (arndtCompositionCount S n k : ℤ) := by
  rw [coeff_arndtGF, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_range]
  split_ifs with h
  · rfl
  · rw [count_eq_zero_of_lt S (by omega), Nat.cast_zero]

private lemma count_zero (n : ℕ) : arndtCompositionCount S n 0 = if n = 0 then 1 else 0 := by
  cases n <;> simp [arndtCompositionCount]

private lemma count_one (hS : ¬ S 0) (n : ℕ) :
    arndtCompositionCount S n 1 = if S n then 1 else 0 := by
  cases n with
  | zero => simp [arndtCompositionCount, hS]
  | succ n => simp [arndtCompositionCount, Nat.antidiagonalTuple_one, Fin.forall_fin_one,
      filter_singleton, apply_ite Finset.card]

end RestrictedArndt

/-- **Pair decomposition of the Arndt generating function.** Let $S$ be a set of positive
integers and let $A_S(x, y)$ be the generating function of Arndt compositions with parts in $S$:
the formal power series in $x$ over $\mathbb{Z}[y]$ whose coefficient of $x^n y^k$ is the number
of Arndt compositions of $n$ with $k$ parts, all in $S$. Put $P_S(x) = \sum_{i \in S} x^i$ and
$Q_S(x) = \sum_{i, j \in S,\ j < i} x^{i+j}$. Then
$$A_S(x, y) \, (1 - y^2 Q_S(x)) = 1 + y P_S(x).$$

Equivalently, $A_S(x, y) = (1 + y P_S(x)) \sum_{m \ge 0} Q_S(x)^m y^{2m}$.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Theorem 1 (`jis-2025-25.3.6-thm-1`). -/
theorem arndtGF_mul_one_sub_pairs (S : ℕ → Prop) [DecidablePred S]
    (hS : ¬ S 0) :
    arndtGF S *
        (1 - PowerSeries.C (Polynomial.X ^ 2) *
          PowerSeries.mk fun n =>
            ((((Finset.range n) ×ˢ (Finset.range n)).filter fun ij =>
              ij.2 < ij.1 ∧ S ij.1 ∧ S ij.2 ∧ ij.1 + ij.2 = n).card : Polynomial ℤ)) =
      1 + PowerSeries.C Polynomial.X *
        PowerSeries.mk fun i => if S i then (1 : Polynomial ℤ) else 0 := by
  let Q := PowerSeries.mk fun n ↦ ((RestrictedArndt.pairs S n).card : Polynomial ℤ)
  let P := PowerSeries.mk fun n ↦ if S n then (1 : Polynomial ℤ) else 0
  change arndtGF S * (1 - PowerSeries.C (Polynomial.X ^ 2) * Q) = 1 + PowerSeries.C Polynomial.X * P
  rw [mul_sub, mul_one, sub_eq_iff_eq_add, mul_left_comm (arndtGF S), mul_comm (arndtGF S) Q]
  apply PowerSeries.ext
  intro n
  simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, P, PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_mul]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.finsetSum_coeff,
    Q, PowerSeries.coeff_mk, Polynomial.coeff_natCast_mul, RestrictedArndt.coeff_coeff]
  by_cases h : S n <;> by_cases hn : n = 0 <;> rcases k with _ | _ | k <;>
    simp_all [RestrictedArndt.count_zero, RestrictedArndt.count_one S hS,
      RestrictedArndt.count_pair, Polynomial.coeff_one, Polynomial.coeff_X]

end

end MetaMathlibExt
