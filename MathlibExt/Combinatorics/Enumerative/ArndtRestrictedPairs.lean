/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Coeff
public import MathlibExt.Combinatorics.Enumerative.ArndtCompositions
public import MathlibExt.NumberTheory.PadovanSequence
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The restricted Arndt generating function

Splitting off the first two parts of a tuple leaves another Arndt composition. Grouping by
both weights counts each descending allowed pair separately, even at the same total weight.
For a lower bound `ℓ ≥ 1` on all parts, clearing the two geometric denominators of the singleton
and pair series gives the formula for the bivariate generating function.
For all-even or all-odd parts, the smaller part of each descending pair determines the
pair at a fixed weight. Clearing the factors $1-x^2$ and $1-x^4$ gives the two parity
identities. All parts are positive, including in the even case.
For parts at most three, specializing the length variable to $1$ and cancelling $1+x^2$
gives the Padovan recurrence, including the initial count for the empty composition.

## References

* Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt Compositions with
  Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer Sequences 28 (2025),
  Article 25.3.6, pp. 1–20, Section 2, Theorem 1 and Corollaries 6 (p. 8) and 7 (p. 9).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Ramirez/ramirez19.pdf
  For the bounded-part count, see also Theorem 2 (p. 5); its proof here uses the generating
  function rather than the paper's bijection.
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

/-- **Weight and length coefficients of the Arndt generating function.** For any set of allowed
parts `S` and any natural indices `n` and `k`, the coefficient of `x^n y^k` is the number of
Arndt compositions of weight `n` and length `k` with parts in `S`. This holds also when `n < k`,
in which case positivity of the parts makes the count zero. -/
lemma coeff_coeff_arndtGF (n k : ℕ) :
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
    Q, PowerSeries.coeff_mk, Polynomial.coeff_natCast_mul, RestrictedArndt.coeff_coeff_arndtGF]
  by_cases h : S n <;> by_cases hn : n = 0 <;> rcases k with _ | _ | k <;>
    simp_all [RestrictedArndt.count_zero, RestrictedArndt.count_one S hS,
      RestrictedArndt.count_pair, Polynomial.coeff_one, Polynomial.coeff_X]

open Finset in
private lemma card_pairs_ge (ℓ n : ℕ) (hℓ : 1 ≤ ℓ) :
    (RestrictedArndt.pairs (fun i => ℓ ≤ i) n).card = (n + 1 - 2 * ℓ) / 2 := by
  rw [← card_range ((n + 1 - 2 * ℓ) / 2)]
  apply card_nbij' (fun p : ℕ × ℕ => p.2 - ℓ) (fun j => (n - (ℓ + j), ℓ + j))
  · rintro ⟨a, b⟩ hp
    obtain ⟨_, hab, _, hb, hs⟩ := (RestrictedArndt.mem_pairs (fun i => ℓ ≤ i)).mp hp
    apply mem_range.mpr
    change b - ℓ < (n + 1 - 2 * ℓ) / 2
    change ℓ ≤ b at hb
    omega
  · intro j hj
    have hj' : j < (n + 1 - 2 * ℓ) / 2 := mem_range.mp hj
    apply (RestrictedArndt.mem_pairs (fun i => ℓ ≤ i)).mpr
    exact ⟨by omega, by omega, show ℓ ≤ n - (ℓ + j) by omega,
      show ℓ ≤ ℓ + j by omega, by omega⟩
  · rintro ⟨a, b⟩ hp
    obtain ⟨_, _, _, hb, hs⟩ := (RestrictedArndt.mem_pairs (fun i => ℓ ≤ i)).mp hp
    change ℓ ≤ b at hb
    change (n - (ℓ + (b - ℓ)), ℓ + (b - ℓ)) = (a, b)
    congr 1 <;> omega
  · intro j _
    exact Nat.add_sub_cancel_left ℓ j

open PowerSeries in
private lemma upperTail_mul_one_sub_X (d : ℕ) :
    (mk fun n => if d ≤ n then (1 : Polynomial ℤ) else 0) * (1 - X) = X ^ d := by
  have h : (mk fun n => if d ≤ n then (1 : Polynomial ℤ) else 0) =
      X ^ d * mk 1 := by
    ext n
    simp [coeff_X_pow_mul']
  rw [h, mul_assoc, mk_one_mul_one_sub_eq_one, mul_one]

/-- **Generating function of Arndt compositions with bounded smallest part.** For a natural
number $\ell \ge 1$, let $B(x, y; \ell)$ be the formal power series in $x$ over $\mathbb{Z}[y]$
whose coefficient of $x^n y^k$ is the number of Arndt compositions of $n$ with $k$ parts, all at
least $\ell$. Then
$$B(x, y; \ell) \left(1 - x - x^2 + x^3 - x^{2\ell+1} y^2\right) = (1 - x^2)(1 - x + x^\ell y).$$

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Corollary 6 (`jis-2025-25.3.6-cor-6`). -/
theorem arndtGF_ge_mul (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    arndtGF (fun i => ℓ ≤ i) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 -
          PowerSeries.X ^ (2 * ℓ + 1) * PowerSeries.C (Polynomial.X ^ 2)) =
      (1 - PowerSeries.X ^ 2) *
        (1 - PowerSeries.X + PowerSeries.X ^ ℓ * PowerSeries.C Polynomial.X) := by
  let P := PowerSeries.mk fun n => if ℓ ≤ n then (1 : Polynomial ℤ) else 0
  let Q := PowerSeries.mk fun n => ((RestrictedArndt.pairs (fun i => ℓ ≤ i) n).card : Polynomial ℤ)
  have hpair : arndtGF (fun i => ℓ ≤ i) * (1 - PowerSeries.C (Polynomial.X ^ 2) * Q) =
      1 + PowerSeries.C Polynomial.X * P := arndtGF_mul_one_sub_pairs _ (by omega)
  have hP : P * (1 - PowerSeries.X) = PowerSeries.X ^ ℓ := upperTail_mul_one_sub_X ℓ
  have hQ : Q * (1 - PowerSeries.X ^ 2) =
      PowerSeries.mk (fun n => if 2 * ℓ + 1 ≤ n then (1 : Polynomial ℤ) else 0) := by
    apply PowerSeries.ext
    intro n
    simp only [Q, mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk,
      card_pairs_ge ℓ _ hℓ]
    by_cases hn : 2 * ℓ + 1 ≤ n
    · have h₂ : 2 ≤ n := by omega
      have hstep : (n + 1 - 2 * ℓ) / 2 = (n - 2 + 1 - 2 * ℓ) / 2 + 1 := by omega
      rw [ite_eq_left hn, ite_eq_left h₂, hstep, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
    · have hzero : (n + 1 - 2 * ℓ) / 2 = 0 := by omega
      have hzero' : (n - 2 + 1 - 2 * ℓ) / 2 = 0 := by omega
      simp [hn, hzero, hzero']
  have hQ' : Q * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) =
      PowerSeries.X ^ (2 * ℓ + 1) := by
    rw [hQ, upperTail_mul_one_sub_X]
  calc
    _ = (arndtGF (fun i => ℓ ≤ i) * (1 - PowerSeries.C (Polynomial.X ^ 2) * Q)) *
          (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) := by rw [← hQ']; ring
    _ = _ := by rw [hpair, ← hP]; ring

private abbrev parityParts (r n : ℕ) := 0 < n ∧ n % 2 = r

-- A pair of weight `n` is determined by its smaller part `2 - r + 2 * j`.
open Finset in
private lemma card_pairs_parity (r n : ℕ) (hr : r ≤ 1) :
    (RestrictedArndt.pairs (parityParts r) n).card =
      if n % 2 = 0 then (n + 2 - 2 * (2 - r)) / 4 else 0 := by
  let d := 2 - r
  have hd : 0 < d ∧ d % 2 = r := by dsimp [d]; omega
  change (RestrictedArndt.pairs (parityParts r) n).card =
    if n % 2 = 0 then (n + 2 - 2 * d) / 4 else 0
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn, ← card_range ((n + 2 - 2 * d) / 4)]
    apply card_nbij' (fun p : ℕ × ℕ => (p.2 - d) / 2) (fun j => (n - (d + 2 * j), d + 2 * j))
    · rintro ⟨a, b⟩ hp
      obtain ⟨_, hba, _, hb, hs⟩ := (RestrictedArndt.mem_pairs (parityParts r)).mp hp
      change 0 < b ∧ b % 2 = r at hb
      apply mem_range.mpr
      change (b - d) / 2 < (n + 2 - 2 * d) / 4
      dsimp [d] at hd ⊢
      omega
    · intro j hj
      have hj' := mem_range.mp hj
      apply (RestrictedArndt.mem_pairs (parityParts r)).mpr
      dsimp only [parityParts, Prod.fst, Prod.snd]
      exact ⟨by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨a, b⟩ hp
      obtain ⟨_, _, _, hb, hs⟩ := (RestrictedArndt.mem_pairs (parityParts r)).mp hp
      change 0 < b ∧ b % 2 = r at hb
      change (n - (d + 2 * ((b - d) / 2)), d + 2 * ((b - d) / 2)) = (a, b)
      dsimp [d] at hd ⊢
      congr 1 <;> omega
    · intro j _
      change (d + 2 * j - d) / 2 = j
      omega
  · rw [ite_eq_right hn]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨a, b⟩ hp
    obtain ⟨_, _, ha, hb, hs⟩ := (RestrictedArndt.mem_pairs (parityParts r)).mp hp
    change 0 < a ∧ a % 2 = r at ha
    change 0 < b ∧ b % 2 = r at hb
    omega

open PowerSeries in
private lemma parityTail_mul_one_sub_X_sq (d : ℕ) :
    (mk fun n => if d ≤ n ∧ n % 2 = d % 2 then (1 : Polynomial ℤ) else 0) *
      (1 - X ^ 2) = X ^ d := by
  apply PowerSeries.ext
  intro n
  simp only [mul_sub, mul_one, map_sub, coeff_mk, coeff_mul_X_pow', coeff_X_pow]
  by_cases hn : n = d
  · subst n
    have h : 2 ≤ d → ¬ (d ≤ d - 2 ∧ (d - 2) % 2 = d % 2) := by omega
    by_cases h₂ : 2 ≤ d
    · simp [h₂, h h₂]
    · simp [h₂]
  · by_cases h : d ≤ n ∧ n % 2 = d % 2
    · have h₂ : 2 ≤ n := by omega
      have h' : d ≤ n - 2 ∧ (n - 2) % 2 = d % 2 := by omega
      simp [h, h₂, h', hn]
    · by_cases h₂ : 2 ≤ n
      · have h' : ¬ (d ≤ n - 2 ∧ (n - 2) % 2 = d % 2) := by omega
        simp [h, h₂, h', hn]
      · simp [h, h₂, hn]

open PowerSeries in
private lemma arndtGF_parity_mul (r : ℕ) (hr : r ≤ 1) :
    arndtGF (fun i => i % 2 = r) *
        ((1 - X ^ 4) * (1 - X ^ 2) - X ^ (2 * (2 - r) + 2) * C (Polynomial.X ^ 2)) =
      (1 - X ^ 4) * (1 - X ^ 2 + X ^ (2 - r) * C Polynomial.X) := by
  let d := 2 - r
  have hd : d % 2 = r := by dsimp [d]; omega
  let P := mk fun n => if parityParts r n then (1 : Polynomial ℤ) else 0
  let Q := mk fun n => ((RestrictedArndt.pairs (parityParts r) n).card : Polynomial ℤ)
  have hpair : arndtGF (parityParts r) * (1 - C (Polynomial.X ^ 2) * Q) =
      1 + C Polynomial.X * P := arndtGF_mul_one_sub_pairs _ (by simp [parityParts])
  have hP : P * (1 - X ^ 2) = X ^ d := by
    have h (n : ℕ) : parityParts r n ↔ d ≤ n ∧ n % 2 = d % 2 := by
      dsimp [parityParts, d] at *
      omega
    simpa only [P, h] using parityTail_mul_one_sub_X_sq d
  have hQ : Q * (1 - X ^ 4) =
      mk (fun n => if 2 * d + 2 ≤ n ∧ n % 2 = (2 * d + 2) % 2 then (1 : Polynomial ℤ) else 0) := by
    apply PowerSeries.ext
    intro n
    simp only [Q, mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, card_pairs_parity r _ hr]
    change ((if n % 2 = 0 then (n + 2 - 2 * d) / 4 else 0 : ℕ) : Polynomial ℤ) -
      (if 4 ≤ n then ((if (n - 4) % 2 = 0 then (n - 4 + 2 - 2 * d) / 4 else 0 : ℕ) :
        Polynomial ℤ) else 0) =
      if 2 * d + 2 ≤ n ∧ n % 2 = (2 * d + 2) % 2 then 1 else 0
    have hd0 : 0 < d := by dsimp [d]; omega
    rw [show (2 * d + 2) % 2 = 0 by omega]
    by_cases hn : n % 2 = 0
    · by_cases h : 2 * d + 2 ≤ n
      · have h₄ : 4 ≤ n := by omega
        have hn' : (n - 4) % 2 = 0 := by omega
        have hstep : (n + 2 - 2 * d) / 4 = (n - 4 + 2 - 2 * d) / 4 + 1 := by omega
        simp [hn, h, h₄, hn', hstep]
      · have hz : (n + 2 - 2 * d) / 4 = 0 := by omega
        have hz' : (n - 4 + 2 - 2 * d) / 4 = 0 := by omega
        simp [h, hz, hz']
    · by_cases h₄ : 4 ≤ n
      · have hn' : (n - 4) % 2 ≠ 0 := by omega
        simp [hn, h₄, hn']
      · simp [hn, h₄]
  have hQ' : Q * (1 - X ^ 4) * (1 - X ^ 2) = X ^ (2 * d + 2) := by
    rw [hQ, parityTail_mul_one_sub_X_sq]
  have hpos : arndtGF (parityParts r) = arndtGF (fun i => i % 2 = r) := by
    apply PowerSeries.ext
    intro n
    simp only [coeff_arndtGF, arndtCompositionCount_pos_and]
  rw [← hpos]
  calc
    _ = (arndtGF (parityParts r) * (1 - C (Polynomial.X ^ 2) * Q)) *
        (1 - X ^ 4) * (1 - X ^ 2) := by rw [← hQ']; ring
    _ = _ := by rw [hpair, ← hP]; ring

/-- **Generating functions of Arndt compositions with even parts and with odd parts.** Let
$A_E(x, y)$ and $A_O(x, y)$ be the formal power series in $x$ over $\mathbb{Z}[y]$ whose
coefficient of $x^n y^k$ is the number of Arndt compositions of $n$ with $k$ parts, all even,
respectively all odd. Then
$$A_E(x, y) \left(1 - x^2 - x^4 + x^6 (1 - y^2)\right) = (1 - x^4)\left(1 - x^2 (1 - y)\right)$$
and
$$A_O(x, y) \left(1 - x^2 + x^6 - x^4 (1 + y^2)\right) = (1 - x^4)(1 - x^2 + x y).$$

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Corollary 7 (`jis-2025-25.3.6-cor-7`). -/
theorem arndtGF_even_odd_mul :
    arndtGF (fun i => i % 2 = 0) *
          (1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 4 +
            PowerSeries.X ^ 6 * (1 - PowerSeries.C (Polynomial.X ^ 2))) =
        (1 - PowerSeries.X ^ 4) *
          (1 - PowerSeries.X ^ 2 * (1 - PowerSeries.C Polynomial.X)) ∧
      arndtGF (fun i => i % 2 = 1) *
          (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 6 -
            PowerSeries.X ^ 4 * (1 + PowerSeries.C (Polynomial.X ^ 2))) =
        (1 - PowerSeries.X ^ 4) *
          (1 - PowerSeries.X ^ 2 + PowerSeries.X * PowerSeries.C Polynomial.X) := by
  constructor
  · have h := arndtGF_parity_mul 0 (by decide)
    norm_num at h
    simp only [map_pow]
    ring_nf at h ⊢
    exact h
  · have h := arndtGF_parity_mul 1 (by decide)
    norm_num at h
    simp only [map_pow]
    ring_nf at h ⊢
    exact h

open PowerSeries in
private theorem arndtGF_le_three_polynomial_identity :
    PowerSeries.map (Polynomial.evalRingHom (1 : ℤ))
        (arndtGF (fun i => 0 < i ∧ i ≤ 3)) * (1 - X ^ 2 - X ^ 3) = 1 + X := by
  let S := fun i : ℕ => 0 < i ∧ i ≤ 3
  have hpair (n : ℕ) : (RestrictedArndt.pairs S n).card =
      if n = 3 ∨ n = 4 ∨ n = 5 then 1 else 0 := by
    by_cases hn : n ≤ 5
    · interval_cases n <;> decide
    · have hE : RestrictedArndt.pairs S n = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨a, b⟩ h
        obtain ⟨_, hba, ha, _, hab⟩ := (RestrictedArndt.mem_pairs S).mp h
        exact (by have := ha.2; omega : False)
      simp [hE, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega]
  have hQ : (mk fun n => ((RestrictedArndt.pairs S n).card : Polynomial ℤ)) =
      X ^ 3 + X ^ 4 + X ^ 5 := by
    apply PowerSeries.ext
    intro n
    simp only [coeff_mk, hpair, map_add, coeff_X_pow]
    by_cases h3 : n = 3 <;> by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;>
      simp_all [eq_comm]
  have hP : (mk fun n => if S n then (1 : Polynomial ℤ) else 0) = X ^ 1 + X ^ 2 + X ^ 3 := by
    apply PowerSeries.ext
    intro n
    have h : S n ↔ n = 1 ∨ n = 2 ∨ n = 3 := by dsimp [S]; omega
    simp only [coeff_mk, h, map_add, coeff_X_pow]
    by_cases h1 : n = 1 <;> by_cases h2 : n = 2 <;> by_cases h3 : n = 3 <;>
      simp_all [eq_comm]
  have h := arndtGF_mul_one_sub_pairs S (by decide)
  change arndtGF S * (1 - C (Polynomial.X ^ 2) *
    (mk fun n => ((RestrictedArndt.pairs S n).card : Polynomial ℤ))) = _ at h
  rw [hQ, hP] at h
  let A := PowerSeries.map (Polynomial.evalRingHom (1 : ℤ)) (arndtGF S)
  have he : A * (1 - (X ^ 3 + X ^ 4 + X ^ 5)) = 1 + (X + X ^ 2 + X ^ 3) := by
    simpa [A] using congrArg (PowerSeries.map (Polynomial.evalRingHom (1 : ℤ))) h
  have hfactor : A * (1 - X ^ 2 - X ^ 3) * (1 + X ^ 2) = (1 + X) * (1 + X ^ 2) := calc
    _ = A * (1 - (X ^ 3 + X ^ 4 + X ^ 5)) := by ring
    _ = 1 + (X + X ^ 2 + X ^ 3) := he
    _ = _ := by ring
  have hnz : (1 + X ^ 2 : PowerSeries ℤ) ≠ 0 := by
    intro hnz
    have h0 := congrArg (PowerSeries.coeff 0) hnz
    norm_num [coeff_X_pow, coeff_one] at h0
  exact mul_right_cancel₀ hnz hfactor

open PowerSeries in
/-- **Arndt compositions with parts at most 3 and the Padovan numbers.** For every $n \ge 0$, the
number of Arndt compositions of $n$ (compositions $(\sigma_1, \dots, \sigma_k)$ with
$\sigma_{2i-1} > \sigma_{2i}$ whenever $2i \le k$) with all parts in $\{1, 2, 3\}$, counting the
empty composition when $n = 0$, equals the shifted Padovan number $s_{n+2}$, where $s_0 = 1$,
$s_1 = 0$, $s_2 = 1$ and $s_{m+3} = s_{m+1} + s_m$. Equivalently, it is the Padovan number $P(n)$
given by $P(0) = P(1) = P(2) = 1$ and $P(n) = P(n-2) + P(n-3)$ for $n \ge 3$.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Theorem 2 (`jis-2025-25.3.6-thm-2`). -/
theorem sum_arndtCompositionCount_le_three (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), arndtCompositionCount (fun i => i ≤ 3) n k =
      shiftedPadovanSequence (n + 2) := by
  let A := PowerSeries.map (Polynomial.evalRingHom (1 : ℤ)) (arndtGF (fun i => 0 < i ∧ i ≤ 3))
  have hc (m : ℕ) : coeff m A =
      ((∑ k ∈ Finset.range (m + 1), arndtCompositionCount (fun i => i ≤ 3) m k : ℕ) : ℤ) := by
    simp [A, coeff_map, coeff_arndtGF, arndtCompositionCount_pos_and]
  have he (m : ℕ) : coeff m (A * (1 - X ^ 2 - X ^ 3)) = coeff m (1 + X) :=
    congrArg (coeff (R := ℤ) m) arndtGF_le_three_polynomial_identity
  simp only [mul_sub, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_one, coeff_X] at he
  suffices h : coeff n A = (shiftedPadovanSequence (n + 2) : ℤ) by
    rw [hc] at h
    exact_mod_cast h
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · simpa using he 0
    · simpa [shiftedPadovanSequence_add_three] using he 1
    · have h0 := he 0
      norm_num at h0
      simpa [shiftedPadovanSequence_add_three, h0, sub_eq_zero] using he 2
    · have hs := he (n + 3)
      have h₂ := ih (n + 1) (by omega)
      have h₃ := ih n (by omega)
      simp only [show 2 ≤ n + 3 by omega, show 3 ≤ n + 3 by omega, ite_true,
        show n + 3 - 2 = n + 1 by omega, show n + 3 - 3 = n by omega,
        show n + 3 ≠ 0 by omega, show n + 3 ≠ 1 by omega, ite_false, add_zero] at hs
      rw [show n + 3 + 2 = (n + 2) + 3 by omega, shiftedPadovanSequence_add_three, Nat.cast_add]
      rw [h₂, h₃] at hs
      simpa only [Nat.add_assoc, Nat.reduceAdd] using (show coeff (n + 3) A =
        (shiftedPadovanSequence (n + 1 + 2) : ℤ) + shiftedPadovanSequence (n + 2) by omega)

end

end MetaMathlibExt
