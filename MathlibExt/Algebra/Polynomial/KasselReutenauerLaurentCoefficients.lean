/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import MathlibExt.Algebra.Polynomial.ChebyshevCPartialSumLaurent
public import MathlibExt.Algebra.Polynomial.KasselReutenauerTopCoefficient
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.Tactic.LinearCombination

/-!
# Absolute coefficient sum of the Kassel–Reutenauer Laurent polynomial

For `n ≥ 1`, the absolute coefficient sum of the Laurent polynomial `Cₙ(q) / qⁿ` is four times
the number of odd divisors of `n`. We obtain a weighted sum of Chebyshev partial sums by
cancelling the even-divisor endpoints of the divisor-count formula. Each odd divisor then
contributes two signed pairs of monomials, with disjoint support between the pairs. For $n\ge 1$,
splitting those divisors by the sign of $r_n(d)$ gives a difference of sums of the $F_k$.
Consequently, for `n ≥ 1`, the Kassel–Reutenauer polynomial equals the `(n - 1)`st Chebyshev
partial sum exactly when `n` is a power of two: that partial sum accounts for just the contribution
of the divisor `1`. When `n ≥ 1`, the same odd-divisor decomposition gives the Laurent
expansion of the polynomial in terms of the two differences of increasing sequences.

## References

* Christian Kassel and Christophe Reutenauer, *Pairs of Intertwined Integer Sequences*,
  Journal of Integer Sequences 29 (2026), Article 26.4.4, pp. 1–25, Lemma 14, Theorem 16 (p. 14),
  Corollary 17 (the power-of-two criterion, numbered Corollary 4.5 in the preprint), Lemma 22,
  Theorem 23, Corollary 24, Lemma 26, and Proposition 27 (p. 23). We derive the odd-divisor formula
  directly from the divisor counts, then use the exponent uniqueness argument of Lemma 22.
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Kassel/kas20.pdf
* Christian Kassel and Christophe Reutenauer, *Complete determination of the zeta function of the
  Hilbert scheme of n points on a two-dimensional torus*, The Ramanujan Journal 46 (2018),
  pp. 633–655, Theorem 1.3 (divisor counts) and Lemma 3.5(ii) (exponent uniqueness).
* `MathlibExt.Algebra.Polynomial.ChebyshevCPartialSumLaurent`,
  `chebyshevCPartialSum_laurent_identity`, supplies the factor rewrite in `prefix_sub_laurent`.
  Its evaluation of monic Chebyshev polynomials also gives the symmetric exponent interval.
-/

open LaurentPolynomial Polynomial

namespace MetaMathlibExt

/-- **Kassel–Reutenauer polynomial.** For a natural number $n$, the Kassel–Reutenauer polynomial
$\bar P_n(X) \in \mathbb{Z}[X]$ is defined by
$$
\bar P_n(X) = a_{n,0} + \sum_{i=1}^{n-1} a_{n,i} \, \bar T_i(X),
$$
where $a_{n,i}$ is the number of divisors $d$ of $n$ with $d(d - 2i) \le 2n$ and
$n < 2d(d - i)$ (equivalently, $(i + \sqrt{2n + i^2})/2 < d \le i + \sqrt{2n + i^2}$), and
$\bar T_i$ is the monic Chebyshev polynomial: $\bar T_0 = 2$, $\bar T_1 = X$ and
$\bar T_{i+2} = X \bar T_{i+1} - \bar T_i$. For $n = 0$ the sum is empty and the set of divisors
of $0$ is taken to be empty, so $\bar P_0 = 0$.

In the paper, $\bar P_n$ is characterized for $n \ge 1$ by
$\bar P_n(q + q^{-1}) = P_n(q)/q^{n-1}$, where $(q - 1)^2 P_n(q)$ is the number of ideals of
codimension $n$ of $\mathbb{F}_q[x, y, x^{-1}, y^{-1}]$; the definition here uses the explicit
expansion (9) and the divisor counts in the proof of Lemma 14 instead.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, (6), (8)–(10), Lemma 14, and Table 2. -/
@[expose] public noncomputable def kasselReutenauerPoly (n : ℕ) : ℤ[X] :=
  (kasselReutenauerCoeff n 0 : ℤ[X]) +
    ∑ i ∈ Finset.Icc 1 (n - 1), (kasselReutenauerCoeff n i : ℤ[X]) * Chebyshev.C ℤ i

/-- **Monomial coefficients of the Kassel–Reutenauer polynomial.** For natural numbers $n$ and
$k$, the coefficient of $X^k$ in $\bar P_n$ is the sum of the coefficients of $X^k$ in
$\bar T_i$ weighted by $a_{n,i}$ for $1 \le i \le n-1$, plus $a_{n,0}$ if $k=0$. -/
public theorem coeff_kasselReutenauerPoly (n k : ℕ) :
    (kasselReutenauerPoly n).coeff k =
      (if k = 0 then (kasselReutenauerCoeff n 0 : ℤ) else 0) +
        ∑ i ∈ Finset.Icc 1 (n - 1),
          (kasselReutenauerCoeff n i : ℤ) * (Chebyshev.C ℤ i).coeff k := by
  simp only [kasselReutenauerPoly, coeff_add, coeff_natCast_ite, finsetSum_coeff,
    coeff_natCast_mul, apply_ite, Nat.cast_zero]

private noncomputable def chebyshevBasis (i : ℕ) : ℤ[X] :=
  if i = 0 then 1 else Chebyshev.C ℤ i

-- The partial sum is zero when its upper endpoint is negative.
private noncomputable def chebyshevPrefix (r : ℤ) : ℤ[X] :=
  if 0 ≤ r then chebyshevCPartialSum r.toNat else 0

private theorem chebyshevPrefix_eq_sum {r : ℤ} {n : ℕ} (hr : r < n) :
    chebyshevPrefix r = ∑ i ∈ Finset.range n, if (i : ℤ) ≤ r then chebyshevBasis i else 0 := by
  rw [chebyshevPrefix, ← Finset.sum_filter]
  split_ifs with h
  · have hfilter : ((Finset.range n).filter fun (i : ℕ) => (i : ℤ) ≤ r) =
        Finset.range (r.toNat + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilter, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _), Nat.succ_eq_add_one,
      Finset.Ico_add_one_right_eq_Icc, chebyshevCPartialSum]
    simp only [chebyshevBasis, ↓reduceIte]
    congr 1
    exact Finset.sum_congr rfl fun i hi =>
      (ite_eq_right (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1)).symm
  · symm
    apply Finset.sum_eq_zero
    intro i hi
    exact (h ((Nat.cast_nonneg i).trans (Finset.mem_filter.mp hi).2)).elim

-- The two tests in `kasselReutenauerCoeff` give the endpoints of a single interval.
private theorem coefficient_interval {d m n i : ℕ} (hd : 0 < d) (hdm : d * m = n) :
    d * (d - 2 * i) ≤ 2 * n ∧ n < 2 * d * (d - i) ↔
      ((d : ℤ) + 1) / 2 - m ≤ i ∧ (i : ℤ) ≤ d - (m : ℤ) / 2 - 1 := by
  rw [← hdm, show 2 * (d * m) = d * (2 * m) by ac_rfl,
    show 2 * d * (d - i) = d * (2 * (d - i)) by ac_rfl,
    Nat.mul_le_mul_left_iff hd, Nat.mul_lt_mul_left hd]
  omega

private theorem kasselReutenauerPoly_eq_endpoint_sum (n : ℕ) (hn : 1 ≤ n) :
    kasselReutenauerPoly n = ∑ p ∈ n.divisorsAntidiagonal,
      (chebyshevPrefix ((p.1 : ℤ) - (p.2 : ℤ) / 2 - 1) -
        chebyshevPrefix (((p.1 : ℤ) + 1) / 2 - p.2 - 1)) := by
  classical
  let upper (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - (p.2 : ℤ) / 2 - 1
  let before (p : ℕ × ℕ) : ℤ := ((p.1 : ℤ) + 1) / 2 - p.2 - 1
  change kasselReutenauerPoly n = ∑ p ∈ n.divisorsAntidiagonal,
    (chebyshevPrefix (upper p) - chebyshevPrefix (before p))
  have hexpand : kasselReutenauerPoly n =
      ∑ i ∈ Finset.range n, (kasselReutenauerCoeff n i : ℤ[X]) * chebyshevBasis i := by
    rw [kasselReutenauerPoly, Finset.sum_range_eq_add_Ico _ (by omega)]
    rw [← Nat.sub_add_cancel hn, Finset.Ico_add_one_right_eq_Icc]
    simp only [Nat.sub_add_cancel hn, chebyshevBasis, ↓reduceIte, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [ite_eq_right (by have := (Finset.mem_Icc.mp hi).1; omega)]
  have hexpandRight : (∑ p ∈ n.divisorsAntidiagonal,
      (chebyshevPrefix (upper p) - chebyshevPrefix (before p))) =
      ∑ p ∈ n.divisorsAntidiagonal, ∑ i ∈ Finset.range n,
        ((if (i : ℤ) ≤ upper p then chebyshevBasis i else 0) -
          (if (i : ℤ) ≤ before p then chebyshevBasis i else 0)) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hdn := Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hp)
    have hu : upper p < n := by dsimp [upper]; omega
    have hb : before p < n := by dsimp [before]; omega
    rw [chebyshevPrefix_eq_sum hu, chebyshevPrefix_eq_sum hb, Finset.sum_sub_distrib]
  rw [hexpand, hexpandRight, Finset.sum_comm (s := n.divisorsAntidiagonal) (t := Finset.range n)]
  apply Finset.sum_congr rfl
  intro i _
  rw [kasselReutenauerCoeff, ← show
      (∑ _d ∈ n.divisors.filter (fun d => d * (d - 2 * i) ≤ 2 * n ∧
          n < 2 * d * (d - i)), chebyshevBasis i) = _ * chebyshevBasis i by
        simp [nsmul_eq_mul], Finset.sum_filter]
  rw [← Nat.sum_divisorsAntidiagonal (fun d _m =>
    if d * (d - 2 * i) ≤ 2 * n ∧ n < 2 * d * (d - i) then chebyshevBasis i else 0)]
  apply Finset.sum_congr rfl
  intro p hp
  have hd := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
  have hm := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
  have hbu : before p ≤ upper p := by dsimp [before, upper]; omega
  simp only [coefficient_interval (Nat.pos_of_ne_zero hd) hprod]
  have hib : ((p.1 : ℤ) + 1) / 2 - p.2 ≤ i ↔ ¬ (i : ℤ) ≤ before p := by
    dsimp [before]
    omega
  simp only [hib]
  change (if ¬ (i : ℤ) ≤ before p ∧ (i : ℤ) ≤ upper p then chebyshevBasis i else 0) =
    (if (i : ℤ) ≤ upper p then chebyshevBasis i else 0) -
      (if (i : ℤ) ≤ before p then chebyshevBasis i else 0)
  by_cases hb' : (i : ℤ) ≤ before p
  · simp [hb', hb'.trans hbu]
  · by_cases hu' : (i : ℤ) ≤ upper p <;> simp [hb', hu']

private def divisorEndpoint (n d : ℕ) : ℤ := (n / d : ℕ) - ((d : ℤ) + 1) / 2

/-- **Signed Chebyshev prefixes over the odd divisors.** For `n ≥ 1`, each odd divisor `d`
contributes `F_r` when `r = n/d - (d+1)/2 ≥ 0` and `-F_(-r-1)` otherwise. The inactive
prefix in the difference is zero. This is the per-divisor form of Theorem 16. -/
public theorem kasselReutenauerPoly_eq_odd_prefixes (n : ℕ) (hn : 1 ≤ n) :
    kasselReutenauerPoly n = ∑ d ∈ n.divisors.filter Odd,
      let r : ℤ := (n / d : ℕ) - ((d : ℤ) + 1) / 2
      (if 0 ≤ r then chebyshevCPartialSum r.toNat else 0) -
        (if 0 ≤ -r - 1 then chebyshevCPartialSum (-r - 1).toNat else 0) := by
  change kasselReutenauerPoly n = ∑ d ∈ n.divisors.filter Odd,
      (chebyshevPrefix (divisorEndpoint n d) - chebyshevPrefix (-divisorEndpoint n d - 1))
  classical
  let upper (p : ℕ × ℕ) : ℤ := (p.2 : ℤ) - (p.1 : ℤ) / 2 - 1
  let before (p : ℕ × ℕ) : ℤ := ((p.1 : ℤ) + 1) / 2 - p.2 - 1
  have hswap : (∑ p ∈ n.divisorsAntidiagonal, chebyshevPrefix (upper p.swap)) =
      ∑ p ∈ n.divisorsAntidiagonal, chebyshevPrefix (upper p) := by
    conv_rhs => rw [← Nat.map_swap_divisorsAntidiagonal]
    rw [Finset.sum_map]
    rfl
  let evens := n.divisorsAntidiagonal.filter (fun p => ¬ Odd p.1)
  let flip (p : ℕ × ℕ) : ℕ × ℕ := (2 * p.2, p.1 / 2)
  have heven (p : ℕ × ℕ) (hp : p ∈ evens) : 2 * (p.1 / 2) = p.1 := by
    have ho := (Finset.mem_filter.mp hp).2
    rw [Nat.odd_iff] at ho
    omega
  have hflip (p : ℕ × ℕ) (hp : p ∈ evens) : flip p ∈ evens := by
    obtain ⟨hp₀, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprod, hn₀⟩ := Nat.mem_divisorsAntidiagonal.mp hp₀
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_, hn₀⟩, ?_⟩
    · change (2 * p.2) * (p.1 / 2) = n
      rw [show (2 * p.2) * (p.1 / 2) = (2 * (p.1 / 2)) * p.2 by ac_rfl, heven p hp, hprod]
    · simp [flip, Nat.odd_iff]
  have hinv (p : ℕ × ℕ) (hp : p ∈ evens) : flip (flip p) = p := by
    apply Prod.ext
    · exact heven p hp
    · dsimp [flip]
      omega
  have hcancel : (∑ p ∈ evens, chebyshevPrefix (upper p)) =
      ∑ p ∈ evens, chebyshevPrefix (before p) := by
    refine Finset.sum_bij' (fun p _ => flip p) (fun p _ => flip p)
      hflip hflip hinv hinv (fun p hp => ?_)
    congr 1
    have h := heven p hp
    dsimp [upper, before, flip]
    omega
  rw [kasselReutenauerPoly_eq_endpoint_sum n hn]
  change (∑ p ∈ n.divisorsAntidiagonal,
    (chebyshevPrefix (upper p.swap) - chebyshevPrefix (before p))) = _
  rw [Finset.sum_sub_distrib, hswap, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => Odd p.1)]
  change (∑ p ∈ n.divisorsAntidiagonal.filter (fun p => Odd p.1),
      (chebyshevPrefix (upper p) - chebyshevPrefix (before p))) +
    (∑ p ∈ evens, (chebyshevPrefix (upper p) - chebyshevPrefix (before p))) = _
  rw [Finset.sum_sub_distrib (s := evens), hcancel, sub_self, add_zero]
  have hodd (p : ℕ × ℕ) (hp : Odd p.1) :
      upper p = (p.2 : ℤ) - ((p.1 : ℤ) + 1) / 2 := by
    obtain ⟨k, hk⟩ := hp
    dsimp [upper]
    omega
  rw [Finset.sum_filter, Nat.sum_divisorsAntidiagonal (fun d m =>
    if Odd d then chebyshevPrefix (upper (d, m)) - chebyshevPrefix (before (d, m)) else 0),
    ← Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  rw [hodd _ (Finset.mem_filter.mp hd).2]
  simp only [divisorEndpoint, before]
  ring_nf

/-- **Odd-divisor formula for the Kassel–Reutenauer polynomials.** Let $n \ge 1$, and for each
odd divisor $d$ of $n$ put $r_n(d) = n/d - (d+1)/2$, an integer. Then the Kassel–Reutenauer
polynomial $\bar P_n$ satisfies
$$
\bar P_n(X) = \sum_{d \mid n,\ d \text{ odd},\ r_n(d) \ge 0} F_{r_n(d)}(X) -
\sum_{d \mid n,\ d \text{ odd},\ r_n(d) < 0} F_{-r_n(d)-1}(X),
$$
where $F_r(X) = 1 + \sum_{k=1}^{r} \bar T_k(X)$ is the partial sum of the monic Chebyshev
polynomials $\bar T_k$.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Theorem 16 (p. 14)
(`jis-2026-26.4.4-thm-16`). -/
public theorem kasselReutenauerPoly_eq_oddDivisor_sum (n : ℕ) (hn : 1 ≤ n) :
    kasselReutenauerPoly n =
      ∑ d ∈ (Nat.divisors n).filter (fun d => Odd d ∧ 0 ≤ ((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)),
          chebyshevCPartialSum (((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)).toNat -
        ∑ d ∈ (Nat.divisors n).filter (fun d => Odd d ∧ ((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) < 0),
          chebyshevCPartialSum (-(((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) - 1).toNat := by
  classical
  have hsign (r : ℤ) : 0 ≤ -r - 1 ↔ r < 0 := by omega
  rw [show kasselReutenauerPoly n = ∑ d ∈ n.divisors.filter Odd,
      (chebyshevPrefix (divisorEndpoint n d) -
        chebyshevPrefix (-divisorEndpoint n d - 1)) from
      kasselReutenauerPoly_eq_odd_prefixes n hn, Finset.sum_sub_distrib]
  simp only [divisorEndpoint, Int.natCast_ediv, Int.natCast_add, Nat.cast_one, Nat.cast_ofNat]
  congr 1
  · rw [← Finset.filter_filter, Finset.sum_filter (s := n.divisors.filter Odd)]
    exact Finset.sum_congr rfl fun _ _ => rfl
  · rw [← Finset.filter_filter, Finset.sum_filter (s := n.divisors.filter Odd)]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [chebyshevPrefix, hsign]

private noncomputable def monomialPair (a : ℤ) : LaurentPolynomial ℤ := T a + T (-a)

private theorem prefix_sub_laurent (r : ℤ) :
    (T 1 - 2 + T (-1)) * aeval (T 1 + T (-1) : LaurentPolynomial ℤ)
        (chebyshevPrefix r - chebyshevPrefix (-r - 1)) =
      monomialPair (-r - 1) - monomialPair r := by
  have hinv : (T 1 * T (-1) : LaurentPolynomial ℤ) = 1 := by
    rw [← T_add]
    exact T_zero
  have hfactor : (T (-1) * (T 1 - 1) ^ 2 : LaurentPolynomial ℤ) = T 1 - 2 + T (-1) := by
    linear_combination (T 1 - 2) * hinv
  have hpartial (k : ℕ) :
      (T 1 - 2 + T (-1)) * aeval (T 1 + T (-1) : LaurentPolynomial ℤ)
          (chebyshevCPartialSum k) = monomialPair ((k : ℤ) + 1) - monomialPair k := by
    rw [← hfactor]
    simpa [monomialPair, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      (chebyshevCPartialSum_laurent_identity k).symm
  by_cases hr : 0 ≤ r
  · rw [chebyshevPrefix, ite_eq_left hr, chebyshevPrefix,
      ite_eq_right (by omega : ¬ 0 ≤ -r - 1), sub_zero, hpartial, Int.toNat_of_nonneg hr]
    simp [monomialPair, sub_eq_add_neg, add_comm]
  · have hs : 0 ≤ -r - 1 := by omega
    rw [chebyshevPrefix, ite_eq_right hr, chebyshevPrefix, ite_eq_left hs, zero_sub,
      map_neg, mul_neg, hpartial, Int.toNat_of_nonneg hs, neg_sub, show -r - 1 + 1 = -r by omega]
    simp [monomialPair, add_comm]

-- For opposite nonzero starting offsets, compare two products whose factor gaps differ by two.
private theorem no_opposite_offsets {h k a : ℤ} (hh : 0 < h) (hk : 0 < k) (ha : 0 < a)
    (heq : h * (h + 1 + 2 * a) = k * (k + 2 * a - 1)) : False := by
  have hz : (h - k + 1) * (h + k) + (2 * a) * (h - k) = 0 := by
    linear_combination heq
  by_cases hle : k ≤ h
  · have hp := mul_pos (show 0 < h - k + 1 by omega) (show 0 < h + k by omega)
    have hq := mul_nonneg (show 0 ≤ 2 * a by omega) (sub_nonneg.mpr hle)
    omega
  · have hp := mul_nonpos_of_nonpos_of_nonneg (show h - k + 1 ≤ 0 by omega)
      (show 0 ≤ h + k by omega)
    have hq := mul_neg_of_pos_of_neg (show 0 < 2 * a by omega) (show h - k < 0 by omega)
    omega

private theorem length_eq_of_abs_offset_eq {n h k a b : ℤ} (hn : 0 < n)
    (hh : 0 < h) (hk : 0 < k) (ha : h * (h + 1 + 2 * a) = 2 * n)
    (hb : k * (k + 1 + 2 * b) = 2 * n) (hab : |a| = |b|) : h = k := by
  have hh' : 0 < h + 1 + 2 * a := pos_of_mul_pos_right (ha.symm ▸ (by omega : 0 < 2 * n)) hh.le
  have hk' : 0 < k + 1 + 2 * b := pos_of_mul_pos_right (hb.symm ▸ (by omega : 0 < 2 * n)) hk.le
  by_cases heq : a = b
  · subst b
    have hz : (h - k) * (h + k + 1 + 2 * a) = 0 := by linear_combination ha - hb
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by omega))
  · have hneg : a = -b := (abs_eq_abs.mp hab).resolve_left heq
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · exfalso
      apply no_opposite_offsets hk hh' (a := b) (by omega)
      have hf : h + 1 + 2 * a + 2 * b - 1 = h := by omega
      rw [hf, mul_comm (h + 1 + 2 * a) h, ha, hb]
    · exfalso
      apply no_opposite_offsets hh hk' (a := a) (by omega)
      have hf : k + 1 + 2 * b + 2 * a - 1 = k := by omega
      rw [hf, mul_comm (k + 1 + 2 * b) k, ha, hb]

-- The two choices for each odd divisor encode the odd and even progression lengths.
private def progressionLength (n : ℕ) (p : ℕ × Bool) : ℕ :=
  if p.2 then 2 * (n / p.1) else p.1

private def progressionOffset (n : ℕ) (p : ℕ × Bool) : ℤ :=
  if p.2 then -divisorEndpoint n p.1 - 1 else divisorEndpoint n p.1

private theorem progression_product {n : ℕ} {p : ℕ × Bool} (hp : p.1 ∈ n.divisors.filter Odd) :
    0 < progressionLength n p ∧
      (progressionLength n p : ℤ) * (progressionLength n p + 1 + 2 * progressionOffset n p) =
        2 * (n : ℤ) := by
  obtain ⟨hd, ho⟩ := Finset.mem_filter.mp hp
  have hdvd := Nat.dvd_of_mem_divisors hd
  have hdpos := Nat.pos_of_mem_divisors hd
  have hprod := Nat.mul_div_cancel' hdvd
  have hm : 0 < n / p.1 := Nat.div_pos (Nat.divisor_le hd) hdpos
  obtain ⟨j, hj⟩ := ho
  have hhalf : 2 * (((p.1 : ℤ) + 1) / 2) = (p.1 : ℤ) + 1 := by omega
  obtain ⟨d, flag⟩ := p
  change d * (n / d) = n at hprod
  cases flag
  · refine ⟨hdpos, ?_⟩
    simp only [progressionLength, progressionOffset, Bool.false_eq_true, ite_false, divisorEndpoint]
    have h : (d : ℤ) + 1 + 2 * ((n / d : ℕ) - ((d : ℤ) + 1) / 2) = 2 * (n / d : ℕ) := by
      change 2 * (((d : ℤ) + 1) / 2) = (d : ℤ) + 1 at hhalf
      omega
    rw [h]
    push_cast
    exact_mod_cast (show d * (2 * (n / d)) = 2 * n by rw [← mul_left_comm, hprod])
  · refine ⟨by simp [progressionLength, hm], ?_⟩
    simp only [progressionLength, progressionOffset, ite_true, divisorEndpoint, Nat.cast_mul,
      Nat.cast_ofNat]
    have h : 2 * ((n / d : ℕ) : ℤ) + 1 +
        2 * (-(((n / d : ℕ) : ℤ) - ((d : ℤ) + 1) / 2) - 1) = d := by
      change 2 * (((d : ℤ) + 1) / 2) = (d : ℤ) + 1 at hhalf
      omega
    rw [h]
    exact_mod_cast (show (2 * (n / d)) * d = 2 * n by rw [mul_assoc, mul_comm (n / d) d, hprod])

private theorem progressionOffset_injOn {n : ℕ} (hn : 1 ≤ n) {p q : ℕ × Bool}
    (hp : p.1 ∈ n.divisors.filter Odd) (hq : q.1 ∈ n.divisors.filter Odd)
    (habs : |progressionOffset n p| = |progressionOffset n q|) : p = q := by
  have hp' := progression_product hp
  have hq' := progression_product hq
  have h := length_eq_of_abs_offset_eq (by omega) (by exact_mod_cast hp'.1)
    (by exact_mod_cast hq'.1) hp'.2 hq'.2 habs
  have heq : progressionLength n p = progressionLength n q := by exact_mod_cast h
  obtain ⟨hd, ho⟩ := Finset.mem_filter.mp hp
  obtain ⟨he, ho'⟩ := Finset.mem_filter.mp hq
  have hdvd := Nat.dvd_of_mem_divisors hd
  have hevd := Nat.dvd_of_mem_divisors he
  rw [Nat.odd_iff] at ho ho'
  obtain ⟨d, b⟩ := p
  obtain ⟨e, c⟩ := q
  cases b <;> cases c <;> simp only [progressionLength, Bool.false_eq_true, ite_false,
    ite_true, Nat.mul_right_inj (by decide : 2 ≠ 0)] at heq
  · exact Prod.ext heq rfl
  · change d % 2 = 1 at ho
    omega
  · change e % 2 = 1 at ho'
    omega
  · exact Prod.ext ((Nat.div_eq_iff_eq_of_dvd_dvd (by omega) hdvd hevd).mp heq) rfl

private noncomputable def signedPairCoeffs (n : ℕ) (p : ℕ × Bool) : ℤ →₀ ℤ :=
  let a := progressionOffset n p
  let c : ℤ := if p.2 then 1 else -1
  Finsupp.single a c + Finsupp.single (-a) c

-- A pair contributes twice, even when the two terms both lie at exponent zero.
private theorem sum_abs_single_pair (a c : ℤ) :
    (Finsupp.single a c + Finsupp.single (-a) c).sum (fun _ x => |x|) = 2 * |c| := by
  by_cases heq : -a = a
  · rw [heq, ← Finsupp.single_add, Finsupp.sum_single_index (by simp), ← two_mul, abs_mul]
    norm_num
  · have hd : Disjoint (Finsupp.single a c).support (Finsupp.single (-a) c).support :=
      (Finset.disjoint_singleton.mpr (Ne.symm heq)).mono Finsupp.support_single_subset
        Finsupp.support_single_subset
    rw [Finsupp.sum_add_index_of_disjoint hd]
    simp [Finsupp.sum_single_index, two_mul]

private theorem sum_abs_sum_of_pairwiseDisjoint {ι : Type*} (s : Finset ι) (f : ι → ℤ →₀ ℤ)
    (hd : (s : Set ι).PairwiseDisjoint (fun x => (f x).support)) :
    (∑ x ∈ s, f x).sum (fun _ c => |c|) = ∑ x ∈ s, (f x).sum (fun _ c => |c|) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hrest : Disjoint (f x).support (∑ y ∈ s, f y).support := by
      apply Disjoint.mono_right Finsupp.support_finsetSum
      rw [Finset.disjoint_biUnion_right]
      intro y hy
      exact hd (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hy)
        (fun heq => hx (heq ▸ hy))
    rw [Finset.sum_insert hx, Finsupp.sum_add_index_of_disjoint hrest, Finset.sum_insert hx,
      ih (fun y hy z hz hne =>
        hd (Finset.mem_insert_of_mem hy) (Finset.mem_insert_of_mem hz) hne)]

private theorem abs_eq_of_mem_pair_support {n : ℕ} {p : ℕ × Bool} {i : ℤ}
    (hi : i ∈ (signedPairCoeffs n p).support) : |i| = |progressionOffset n p| := by
  have h := Finsupp.support_add hi
  rw [Finset.mem_union] at h
  rcases h with h | h
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h), abs_neg]

-- Each selected odd divisor contributes four to the absolute coefficient sum.
private theorem sum_abs_odd_prefixes {n : ℕ} (hn : 1 ≤ n) {s : Finset ℕ}
    (hs : s ⊆ n.divisors.filter Odd) :
    ((T 1 - 2 + T (-1)) * aeval (T 1 + T (-1) : LaurentPolynomial ℤ)
        (∑ d ∈ s, (chebyshevPrefix (divisorEndpoint n d) -
          chebyshevPrefix (-divisorEndpoint n d - 1)))).coeff.sum (fun _ c => |c|) =
      4 * (s.card : ℤ) := by
  classical
  let pairs := s ×ˢ (Finset.univ : Finset Bool)
  have hcoeff : ((T 1 - 2 + T (-1)) * aeval (T 1 + T (-1) : LaurentPolynomial ℤ)
      (∑ d ∈ s, (chebyshevPrefix (divisorEndpoint n d) -
        chebyshevPrefix (-divisorEndpoint n d - 1)))).coeff =
      ∑ p ∈ pairs, signedPairCoeffs n p := by
    rw [map_sum, Finset.mul_sum]
    simp_rw [prefix_sub_laurent, AddMonoidAlgebra.coeff_sum]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro d _
    rw [Fintype.univ_bool, Finset.sum_pair (by decide)]
    ext i
    simp [monomialPair, signedPairCoeffs, progressionOffset, AddMonoidAlgebra.coeff_add,
      Finsupp.single_apply, sub_eq_add_neg, neg_ite, add_assoc, add_comm, add_left_comm]
  rw [hcoeff, sum_abs_sum_of_pairwiseDisjoint]
  · calc
      ∑ p ∈ pairs, (signedPairCoeffs n p).sum (fun _ c => |c|) = ∑ _p ∈ pairs, (2 : ℤ) := by
        apply Finset.sum_congr rfl
        intro p _
        unfold signedPairCoeffs
        rw [sum_abs_single_pair]
        cases p.2 <;> norm_num
      _ = 4 * (s.card : ℤ) := by
        simp [pairs, Finset.card_product]
        ring
  · intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact hpq (progressionOffset_injOn hn (hs (Finset.mem_product.mp hp).1)
      (hs (Finset.mem_product.mp hq).1)
      ((abs_eq_of_mem_pair_support hi).symm.trans (abs_eq_of_mem_pair_support hj)))

/-- **The absolute coefficient sum of $C_n$ counts odd divisors.** Let $n \ge 1$, let $\bar P_n$ be
the Kassel–Reutenauer polynomial, and write $C_n(q)/q^n$ for the Laurent polynomial
$(q - 2 + q^{-1})\,\bar P_n(q + q^{-1})$ in $\mathbb{Z}[q, q^{-1}]$. Then the sum of the absolute
values of the coefficients of $C_n(q)/q^n$ equals four times the number of odd divisors of $n$.

Multiplying by $q^n$ does not change the coefficients, so this is the source's statement about
the polynomial $C_n(q)$.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Corollary 24
(`jis-2026-26.4.4-cor-24`). -/
public theorem kasselReutenauer_C_abs_coeff_sum (n : ℕ) (hn : 1 ≤ n) :
    ((LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) *
        aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
          (kasselReutenauerPoly n)).coeff.sum (fun _ c => |c|) =
      4 * (((Nat.divisors n).filter Odd).card : ℤ) := by
  rw [show kasselReutenauerPoly n = ∑ d ∈ n.divisors.filter Odd,
      (chebyshevPrefix (divisorEndpoint n d) -
        chebyshevPrefix (-divisorEndpoint n d - 1)) from
      kasselReutenauerPoly_eq_odd_prefixes n hn]
  exact sum_abs_odd_prefixes hn (Finset.Subset.refl _)

private theorem oddDivisors_eq_singleton_iff {n : ℕ} (hn : n ≠ 0) :
    n.divisors.filter Odd = {1} ↔ ∃ k : ℕ, n = 2 ^ k := by
  constructor
  · intro h
    obtain ⟨k, m, hm, heq⟩ := Nat.exists_eq_two_pow_mul_odd hn
    have hmem : m ∈ n.divisors.filter Odd := by
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hn⟩, hm⟩
      rw [heq]
      exact dvd_mul_left _ _
    rw [h, Finset.mem_singleton] at hmem
    exact ⟨k, by simpa only [hmem, mul_one] using heq⟩
  · rintro ⟨k, rfl⟩
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · simp
    · intro d hd
      obtain ⟨hd, hodd⟩ := Finset.mem_filter.mp hd
      exact Nat.eq_one_of_dvd_coprimes ((Nat.coprime_two_right.mpr hodd).pow_right k) dvd_rfl
        (Nat.dvd_of_mem_divisors hd)

/-- **$\bar P_n$ equals $F_{n-1}$ exactly for powers of two.** Let $n \ge 1$, let $\bar P_n$ be the
Kassel–Reutenauer polynomial, and let $F_{n-1} = 1 + \sum_{k=1}^{n-1} \bar T_k$ be the partial
sum of the monic Chebyshev polynomials. Then $\bar P_n = F_{n-1}$ if and only if $n = 2^k$ for
some natural number $k$.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Corollary 4.5
(`jis-2026-26.4.4-cor-17`). -/
public theorem kasselReutenauerPoly_eq_chebyshevCPartialSum_iff (n : ℕ) (hn : 1 ≤ n) :
    kasselReutenauerPoly n = chebyshevCPartialSum (n - 1) ↔ ∃ k : ℕ, n = 2 ^ k := by
  classical
  have hn₀ : n ≠ 0 := Nat.ne_of_gt hn
  have h1 : 1 ∈ n.divisors.filter Odd := by simp [hn₀]
  have hprefix : (∑ d ∈ ({1} : Finset ℕ), (chebyshevPrefix (divisorEndpoint n d) -
      chebyshevPrefix (-divisorEndpoint n d - 1))) = chebyshevCPartialSum (n - 1) := by
    simp only [Finset.sum_singleton, divisorEndpoint, Nat.div_one, Nat.cast_one,
      show ((1 : ℤ) + 1) / 2 = 1 by decide]
    rw [chebyshevPrefix, ite_eq_left (by omega), chebyshevPrefix, ite_eq_right (by omega), sub_zero]
    congr 1
    omega
  rw [← oddDivisors_eq_singleton_iff hn₀]
  constructor
  · intro h
    have hcard := sum_abs_odd_prefixes hn (Finset.singleton_subset_iff.mpr h1)
    rw [hprefix, ← h, kasselReutenauer_C_abs_coeff_sum n hn, Finset.card_singleton] at hcard
    have hc : (n.divisors.filter Odd).card = 1 := by omega
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hc
    rw [hd, Finset.mem_singleton] at h1
    rwa [← h1] at hd
  · intro h
    rw [show kasselReutenauerPoly n = ∑ d ∈ n.divisors.filter Odd,
        (chebyshevPrefix (divisorEndpoint n d) -
          chebyshevPrefix (-divisorEndpoint n d - 1)) from
        kasselReutenauerPoly_eq_odd_prefixes n hn, h, hprefix]

private theorem twice_progression_sum (h : ℕ) (a : ℤ) :
    2 * ∑ j ∈ Finset.Icc (a + 1) (a + h), j = (h : ℤ) * (h + 1 + 2 * a) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hs : Finset.Icc (a + 1) (a + (h + 1 : ℕ)) =
        insert (a + h + 1) (Finset.Icc (a + 1) (a + h)) := by
      ext j
      simp only [Nat.cast_add, Nat.cast_one, Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hs, Finset.sum_insert (by simp)]
    push_cast
    linear_combination ih

private def progressionIndices (n : ℕ) : Finset (ℕ × ℤ) :=
  (Finset.Icc 1 (2 * n) ×ˢ Finset.Icc (-(n : ℤ)) n).filter
    (fun p : ℕ × ℤ => ∑ j ∈ Finset.Icc (p.2 + 1) (p.2 + p.1), j = n)

private theorem progression_mem {n : ℕ} {p : ℕ × Bool} (hp : p.1 ∈ n.divisors.filter Odd) :
    (progressionLength n p, progressionOffset n p) ∈ progressionIndices n := by
  obtain ⟨hlen, hprod⟩ := progression_product hp
  obtain ⟨hd, ho⟩ := Finset.mem_filter.mp hp
  have hdn := Nat.divisor_le hd
  have hdpos := Nat.pos_of_mem_divisors hd
  have hq := Nat.div_le_self n p.1
  have hq0 : (0 : ℤ) ≤ (↑(n / p.1 : ℕ) : ℤ) := Nat.cast_nonneg _
  have hsum := twice_progression_sum (progressionLength n p) (progressionOffset n p)
  rw [hprod] at hsum
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hlen, ?_⟩,
    Finset.mem_Icc.mpr ?_⟩, by dsimp only; omega⟩
  · unfold progressionLength
    split <;> omega
  · unfold progressionOffset divisorEndpoint
    split <;> omega

private theorem progression_surj {n h : ℕ} {a : ℤ}
    (hp : (h, a) ∈ progressionIndices n) :
    ∃ p ∈ n.divisors.filter Odd ×ˢ (Finset.univ : Finset Bool),
      (progressionLength n p, progressionOffset n p) = (h, a) := by
  obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hp
  have hh := (Finset.mem_Icc.mp (Finset.mem_product.mp hm).1).1
  change 1 ≤ h at hh
  change ∑ j ∈ Finset.Icc (a + 1) (a + h), j = n at hs
  have heq := twice_progression_sum h a
  rw [hs] at heq
  have hn : 0 < n := by
    have hbound := (Finset.mem_Icc.mp (Finset.mem_product.mp hm).1).2
    change h ≤ 2 * n at hbound
    omega
  have hk : 0 < (h : ℤ) + 1 + 2 * a :=
    pos_of_mul_pos_right (by rw [← heq]; positivity) (Nat.cast_nonneg _)
  let k := ((h : ℤ) + 1 + 2 * a).toNat
  have hk' : (k : ℤ) = h + 1 + 2 * a := Int.toNat_of_nonneg hk.le
  have hprod : h * k = 2 * n := by exact_mod_cast (show (h : ℤ) * k = 2 * n by rw [hk', ← heq])
  have lift (d : ℕ) (b : Bool) (hd : d ∈ n.divisors.filter Odd)
      (hl : progressionLength n (d, b) = h) :
      (progressionLength n (d, b), progressionOffset n (d, b)) = (h, a) := by
    have hp' := (progression_product (p := (d, b)) hd).2
    rw [hl] at hp'
    refine Prod.ext hl ?_
    have := mul_left_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hh) : (h : ℤ) ≠ 0)
      (hp'.trans heq)
    change progressionOffset n (d, b) = a
    omega
  by_cases ho : Odd h
  · have he : 2 * (k / 2) = k := by rw [Nat.odd_iff] at ho; omega
    have hd : h * (k / 2) = n := by
      have heq' : 2 * (h * (k / 2)) = 2 * n := by rw [mul_left_comm, he, hprod]
      omega
    have hmem : h ∈ n.divisors.filter Odd :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨_, hd.symm⟩, hn.ne'⟩, ho⟩
    exact ⟨(h, false), Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩, lift _ _ hmem rfl⟩
  · have he : 2 * (h / 2) = h := by rw [Nat.odd_iff] at ho; omega
    have hodd : Odd k := by rw [Nat.odd_iff] at *; omega
    have hd : k * (h / 2) = n := by
      have heq' : 2 * (k * (h / 2)) = 2 * n := by
        rw [mul_left_comm, he, mul_comm k h, hprod]
      omega
    have hmem : k ∈ n.divisors.filter Odd :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨_, hd.symm⟩, hn.ne'⟩, hodd⟩
    refine ⟨(k, true), Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩, lift _ _ hmem ?_⟩
    change 2 * (n / k) = h
    rw [← hd, Nat.mul_div_cancel_left _ (by omega : 0 < k), he]

private theorem laurent_progression_sum (n : ℕ) (hn : 1 ≤ n) :
    (T 1 - 2 + T (-1)) * aeval (T 1 + T (-1) : LaurentPolynomial ℤ) (kasselReutenauerPoly n) =
      ∑ p ∈ progressionIndices n, (-1) ^ p.1 * monomialPair p.2 := by
  classical
  let s := n.divisors.filter Odd
  let pairs := s ×ˢ (Finset.univ : Finset Bool)
  calc
    _ = ∑ p ∈ pairs,
        (if p.2 then 1 else -1 : LaurentPolynomial ℤ) * monomialPair (progressionOffset n p) := by
      rw [show kasselReutenauerPoly n = ∑ d ∈ n.divisors.filter Odd,
          (chebyshevPrefix (divisorEndpoint n d) -
            chebyshevPrefix (-divisorEndpoint n d - 1)) from
          kasselReutenauerPoly_eq_odd_prefixes n hn, map_sum, Finset.mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [prefix_sub_laurent, Fintype.univ_bool, Finset.sum_pair (by decide)]
      simp [progressionOffset, sub_eq_add_neg, add_comm]
    _ = _ := by
      apply Finset.sum_bij (fun p _ => (progressionLength n p, progressionOffset n p))
      · exact fun _ hp => progression_mem (Finset.mem_product.mp hp).1
      · intro p hp q hq he
        exact progressionOffset_injOn hn (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hq).1
          (congrArg (fun z : ℕ × ℤ => |z.2|) he)
      · rintro ⟨h, a⟩ hp
        obtain ⟨p, hp', he⟩ := progression_surj hp
        exact ⟨p, hp', he⟩
      · rintro ⟨d, b⟩ hp
        have ho := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        change Odd d at ho
        cases b
        · simp [progressionLength, ho.neg_one_pow]
        · simp [progressionLength, pow_mul]

private theorem odd_divisor_terms (n : ℕ) (hn : 1 ≤ n) :
    (T 1 - 2 + T (-1)) * aeval (T 1 + T (-1) : LaurentPolynomial ℤ) (kasselReutenauerPoly n) =
      ∑ d ∈ n.divisors.filter Odd, (T (((n / d : ℕ) : ℤ) - ((d - 1) / 2 : ℕ)) +
        T (-((n / d : ℕ) : ℤ) + ((d - 1) / 2 : ℕ)) -
        T (((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) -
        T (-((n / d : ℕ) : ℤ) + ((d + 1) / 2 : ℕ))) := by
  rw [show kasselReutenauerPoly n = ∑ d ∈ n.divisors.filter Odd,
      (chebyshevPrefix (divisorEndpoint n d) -
        chebyshevPrefix (-divisorEndpoint n d - 1)) from
      kasselReutenauerPoly_eq_odd_prefixes n hn, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have ho := (Finset.mem_filter.mp hd).2
  rw [Nat.odd_iff] at ho
  rw [prefix_sub_laurent]
  simp only [monomialPair, divisorEndpoint]
  have hv : (↑(n / d) : ℤ) - ((↑d + 1) / 2) = ↑(n / d) - ↑((d + 1) / 2) := by omega
  rw [hv]
  have hu : -(↑(n / d) - (↑((d + 1) / 2) : ℤ)) - 1 = -↑(n / d) + ↑((d - 1) / 2) := by omega
  rw [hu, neg_add, neg_neg, neg_sub,
    show (↑((d + 1) / 2) : ℤ) - ↑(n / d) = -↑(n / d) + ↑((d + 1) / 2) by omega,
    ← sub_eq_add_neg]
  abel

private def nonzeroPair (a : ℤ) : Multiset ℤ := ({a, -a} : Multiset ℤ).filter (· ≠ 0)

private theorem nonzeroPair_nodup (a : ℤ) : (nonzeroPair a).Nodup := by
  by_cases ha : a = 0
  · simp [nonzeroPair, ha, ← Multiset.cons_zero]
  · have hne : a ≠ -a := by omega
    exact Multiset.Nodup.filter _ (by simpa [Multiset.insert_eq_cons] using hne)

private theorem nonzeroPair_abs {a x : ℤ} (hx : x ∈ nonzeroPair a) : |x| = |a| := by
  have hx' := Multiset.mem_of_mem_filter hx
  change x ∈ a ::ₘ {-a} at hx'
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx'
  rcases hx' with rfl | rfl <;> simp

private def divisorExponents (n d : ℕ) : Multiset ℤ :=
  nonzeroPair (progressionOffset n (d, true)) + nonzeroPair (progressionOffset n (d, false))

private theorem exponents_nodup (n : ℕ) (hn : 1 ≤ n) (s : Finset ℕ)
    (hs : s ⊆ n.divisors.filter Odd) : (s.val.bind (divisorExponents n)).Nodup := by
  classical
  have separate {d e : ℕ} {b c : Bool} {x : ℤ} (hd : d ∈ n.divisors.filter Odd)
      (he : e ∈ n.divisors.filter Odd) (hx : x ∈ nonzeroPair (progressionOffset n (d, b)))
      (hy : x ∈ nonzeroPair (progressionOffset n (e, c))) : (d, b) = (e, c) :=
    progressionOffset_injOn hn hd he ((nonzeroPair_abs hx).symm.trans (nonzeroPair_abs hy))
  induction s using Finset.induction_on with
  | empty => simp
  | insert d s hds ih =>
    have hd := hs (Finset.mem_insert_self _ _)
    have hs' : s ⊆ n.divisors.filter Odd := fun _ ht => hs (Finset.mem_insert_of_mem ht)
    rw [Finset.insert_val_of_notMem hds, Multiset.cons_bind, Multiset.nodup_add]
    refine ⟨?_, ih hs', ?_⟩
    · rw [divisorExponents, Multiset.nodup_add]
      refine ⟨nonzeroPair_nodup _, nonzeroPair_nodup _, Multiset.disjoint_left.mpr ?_⟩
      intro x hx hy
      have eq := separate hd hd hx hy
      exact Bool.noConfusion (congrArg Prod.snd eq)
    · apply Multiset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨e, he, hy⟩ := Multiset.mem_bind.mp hy
      have hne : d ≠ e := fun hh => hds (hh ▸ he)
      rw [divisorExponents, Multiset.mem_add] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy <;>
        exact hne (congrArg Prod.fst (separate hd (hs' he) hx hy))

private theorem divisor_exponents_eq (n d : ℕ) (hd : d ∈ n.divisors.filter Odd) :
    (Multiset.filter (· ≠ 0) ({((n / d : ℕ) : ℤ) - ((d - 1) / 2 : ℕ),
      -((n / d : ℕ) : ℤ) + ((d - 1) / 2 : ℕ), ((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ),
      -((n / d : ℕ) : ℤ) + ((d + 1) / 2 : ℕ)} : Multiset ℤ)) = divisorExponents n d := by
  have ho := (Finset.mem_filter.mp hd).2
  rw [Nat.odd_iff] at ho
  have ha : progressionOffset n (d, true) = -↑(n / d) + (↑((d - 1) / 2) : ℤ) := by
    dsimp [progressionOffset, divisorEndpoint]
    omega
  have hb : progressionOffset n (d, false) = ↑(n / d) - (↑((d + 1) / 2) : ℤ) := by
    dsimp [progressionOffset, divisorEndpoint]
  rw [divisorExponents, nonzeroPair, nonzeroPair, ha, hb, ← Multiset.filter_add]
  congr 1
  rw [show -(-↑(n / d) + (↑((d - 1) / 2) : ℤ)) = ↑(n / d) - (↑((d - 1) / 2) : ℤ) by omega,
    show -(↑(n / d) - (↑((d + 1) / 2) : ℤ)) = -↑(n / d) + (↑((d + 1) / 2) : ℤ) by omega]
  simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  apply Multiset.cons_swap

/-- **Increasing-sequence and odd-divisor formulas for $C_n(q)/q^n$.** Let $n \ge 1$, let
$\bar P_n$ be the Kassel–Reutenauer polynomial, and write $C_n(q)/q^n$ for the Laurent polynomial
$(q - 2 + q^{-1})\,\bar P_n(q + q^{-1})$ in $\mathbb{Z}[q, q^{-1}]$. For integers $h \ge 1$ and
$a$ let $IS(a, h) = \{a + 1, \dots, a + h\}$.

(i) We have

$$
\frac{C_n(q)}{q^n} = \sum_{(h, a)} (-1)^h \left(q^a + q^{-a}\right),
$$

where the sum runs over the pairs of integers $(h, a)$ with $1 \le h \le 2n$ and $-n \le a \le n$
such that the elements of $IS(a, h)$ sum to $n$. Moreover, if $h, h' \ge 1$ and $a, a'$ are
integers such that the elements of $IS(a, h)$ and those of $IS(a', h')$ both sum to $n$, and
$|a| = |a'|$, then $h = h'$ and $a = a'$.

(ii) For an odd divisor $d$ of $n$ put $u_d = n/d - (d - 1)/2$ and $v_d = n/d - (d + 1)/2$. Then

$$
\frac{C_n(q)}{q^n} = \sum_{d \mid n,\ d \text{ odd}} (q^{u_d} + q^{-u_d} - q^{v_d} - q^{-v_d}),
$$

and in the list of the exponents $u_d, -u_d, v_d, -v_d$ over all odd divisors $d$ of $n$, the
nonzero entries are pairwise distinct.

Every pair $(h, a)$ with $h \ge 1$ such that the elements of $IS(a, h)$ sum to $n$ satisfies
$h \le 2n$ and $|a| \le n$, so the sum in (i) runs over all such sequences.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Theorem 23 (Theorem 5.3 in the preprint)
(`jis-2026-26.4.4-thm-23`). -/
public theorem kasselReutenauer_C_div_pow_increasingSequences (n : ℕ) (hn : 1 ≤ n) :
    ((LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) *
        aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
          (kasselReutenauerPoly n) =
      ∑ p ∈ (Finset.Icc 1 (2 * n) ×ˢ Finset.Icc (-(n : ℤ)) n).filter
          (fun p : ℕ × ℤ => ∑ j ∈ Finset.Icc (p.2 + 1) (p.2 + p.1), j = n),
        (-1) ^ p.1 * (LaurentPolynomial.T p.2 + LaurentPolynomial.T (-p.2))) ∧
    (∀ h h' : ℕ, ∀ a a' : ℤ, 1 ≤ h → 1 ≤ h' → ∑ j ∈ Finset.Icc (a + 1) (a + h), j = n →
      ∑ j ∈ Finset.Icc (a' + 1) (a' + h'), j = n → |a| = |a'| → h = h' ∧ a = a') ∧
    ((LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) *
        aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
          (kasselReutenauerPoly n) =
      ∑ d ∈ (Nat.divisors n).filter Odd,
        (LaurentPolynomial.T (((n / d : ℕ) : ℤ) - ((d - 1) / 2 : ℕ)) +
          LaurentPolynomial.T (-((n / d : ℕ) : ℤ) + ((d - 1) / 2 : ℕ)) -
          LaurentPolynomial.T (((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) -
          LaurentPolynomial.T (-((n / d : ℕ) : ℤ) + ((d + 1) / 2 : ℕ)))) ∧
    ((((Nat.divisors n).filter Odd).val.bind (fun d =>
        ({((n / d : ℕ) : ℤ) - ((d - 1) / 2 : ℕ), -((n / d : ℕ) : ℤ) + ((d - 1) / 2 : ℕ),
          ((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ), -((n / d : ℕ) : ℤ) + ((d + 1) / 2 : ℕ)} :
          Multiset ℤ))).filter (· ≠ 0)).Nodup := by
  refine ⟨laurent_progression_sum n hn, ?_, odd_divisor_terms n hn, ?_⟩
  · intro h k a b hh hk ha hb hab
    have hp := twice_progression_sum h a
    have hq := twice_progression_sum k b
    rw [ha] at hp
    rw [hb] at hq
    have he : h = k := by
      exact_mod_cast length_eq_of_abs_offset_eq (by exact_mod_cast hn : (0 : ℤ) < n)
        (by exact_mod_cast hh) (by exact_mod_cast hk) hp.symm hq.symm hab
    subst k
    have hc := mul_left_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hh) : (h : ℤ) ≠ 0)
      (hp.symm.trans hq)
    exact ⟨rfl, by omega⟩
  · rw [Multiset.filter_bind]
    have he := Multiset.bind_congr (m := (n.divisors.filter Odd).val)
      (fun d hd => divisor_exponents_eq n d hd)
    rw [he]
    exact exponents_nodup n hn _ (fun _ h => h)

private theorem aeval_chebyshevCPartialSum_eq_sum_Icc (r : ℕ) :
    aeval (T 1 + T (-1) : LaurentPolynomial ℤ) (chebyshevCPartialSum r) =
      ∑ i ∈ Finset.Icc (-(r : ℤ)) r, T i := by
  have hinv : (T 1 * T (-1) : LaurentPolynomial ℤ) = 1 := by rw [← T_add, add_neg_cancel]; simp
  have hC (k : ℕ) : aeval (T 1 + T (-1) : LaurentPolynomial ℤ) (Chebyshev.C ℤ k) =
      T (k : ℤ) + T (-(k : ℤ)) := by
    rw [Chebyshev.aeval_C, ← dickson_one_one_eq_chebyshev_C, dickson_one_one_eval_add_inv _ _ hinv]
    simp [T_pow]
  induction r with
  | zero => simp [chebyshevCPartialSum_zero]
  | succ r ih =>
    have hs : Finset.Icc (-(↑(r + 1) : ℤ)) (↑(r + 1) : ℤ) =
        insert (↑(r + 1) : ℤ) (insert (-(↑(r + 1) : ℤ)) (Finset.Icc (-(r : ℤ)) r)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    rw [chebyshevCPartialSum_succ, map_add, ih, hC, hs, Finset.sum_insert, Finset.sum_insert]
    · abel
    · simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    · simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]; omega

private theorem increasingSequences_right_endpoint {n d : ℕ}
    (hd : d ∈ n.divisors.filter Odd) :
    -divisorEndpoint n d - 1 + ((2 * n / d : ℕ) : ℤ) = divisorEndpoint n d + d := by
  obtain ⟨hd, ho⟩ := Finset.mem_filter.mp hd
  rw [Nat.mul_div_assoc 2 (Nat.dvd_of_mem_divisors hd), Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨k, hk⟩ := ho
  dsimp only [divisorEndpoint]
  omega

private theorem aeval_prefix_sub_prefix (r b : ℤ) (hb : r < b) (hb' : -r ≤ b) :
    aeval (T 1 + T (-1) : LaurentPolynomial ℤ)
        (chebyshevPrefix r - chebyshevPrefix (-r - 1)) =
      (if 0 ≤ r then ∑ i ∈ Finset.Icc (-r) b \ Finset.Icc (r + 1) b, T i else 0) -
      (if r < 0 then ∑ i ∈ Finset.Icc (r + 1) b \ Finset.Icc (-r) b, T i else 0) := by
  rw [map_sub]
  by_cases hr : 0 ≤ r
  · have hs : Finset.Icc (-r) b \ Finset.Icc (r + 1) b = Finset.Icc (-r) r := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_Icc]
      omega
    simp only [chebyshevPrefix, ite_eq_left hr, ite_eq_right (not_lt_of_ge hr),
      ite_eq_right (show ¬ 0 ≤ -r - 1 by omega), map_zero, sub_zero,
      aeval_chebyshevCPartialSum_eq_sum_Icc, Int.toNat_of_nonneg hr, hs]
  · have hs : Finset.Icc (r + 1) b \ Finset.Icc (-r) b = Finset.Icc (r + 1) (-r - 1) := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_Icc]
      omega
    have hr' : 0 ≤ -r - 1 := by omega
    simp only [chebyshevPrefix, ite_eq_right hr, ite_eq_left (lt_of_not_ge hr),
      ite_eq_left hr', map_zero, aeval_chebyshevCPartialSum_eq_sum_Icc, Int.toNat_of_nonneg hr',
      show -(-r - 1) = r + 1 by omega, hs]

/-- **Increasing-sequence formula for the Kassel–Reutenauer polynomials.** Let $n \ge 1$ and
work in the ring $\mathbb{Z}[q, q^{-1}]$ of Laurent polynomials. For integers $a$ and $h$ let
$IS(a, h) = \{a+1, \dots, a+h\}$. For an odd divisor $d$ of $n$ put $r_n(d) = n/d - (d+1)/2$,
$A_d = IS(r_n(d), d)$ and $\check A_d = IS(-r_n(d) - 1, 2n/d)$. Then the Kassel–Reutenauer
polynomial $\bar P_n$ satisfies
$$
\bar P_n(q + q^{-1}) = \sum_{d \mid n,\ d \text{ odd},\ r_n(d) \ge 0}\
\sum_{i \in \check A_d \setminus A_d} q^i -
\sum_{d \mid n,\ d \text{ odd},\ r_n(d) < 0}\ \sum_{i \in A_d \setminus \check A_d} q^i.
$$

The left-hand side is the paper's $P_n(q)/q^{n-1}$.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Proposition 27 (p. 23)
(`jis-2026-26.4.4-prop-27`). -/
public theorem kasselReutenauerPoly_laurent_increasingSequences (n : ℕ) (hn : 1 ≤ n) :
    aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
        (kasselReutenauerPoly n) =
      ∑ d ∈ (Nat.divisors n).filter (fun d => Odd d ∧ 0 ≤ ((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)),
          ∑ i ∈ Finset.Icc (-(((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)))
                (-(((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) - 1 + ((2 * n / d : ℕ) : ℤ)) \
              Finset.Icc (((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) + 1)
                (((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) + d),
            LaurentPolynomial.T i -
        ∑ d ∈ (Nat.divisors n).filter
            (fun d => Odd d ∧ ((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) < 0),
          ∑ i ∈ Finset.Icc (((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) + 1)
                (((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) + d) \
              Finset.Icc (-(((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)))
                (-(((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) - 1 + ((2 * n / d : ℕ) : ℤ)),
            LaurentPolynomial.T i := by
  let r (d : ℕ) := divisorEndpoint n d
  have hcast (d : ℕ) : r d = ((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) := by
    simp only [r, divisorEndpoint, Int.natCast_ediv, Int.natCast_add, Nat.cast_one, Nat.cast_ofNat]
  simp only [← hcast]
  have hsum : kasselReutenauerPoly n = ∑ d ∈ n.divisors.filter Odd,
      (chebyshevPrefix (r d) - chebyshevPrefix (-r d - 1)) :=
    kasselReutenauerPoly_eq_odd_prefixes n hn
  rw [hsum, map_sum]
  simp only [← Finset.filter_filter, Finset.sum_filter (s := n.divisors.filter Odd),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hb := increasingSequences_right_endpoint hd
  change -r d - 1 + ((2 * n / d : ℕ) : ℤ) = r d + d at hb
  rw [hb]
  apply aeval_prefix_sub_prefix
  · have hd' := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
    exact lt_add_of_pos_right _ (by exact_mod_cast hd')
  · have hp : 0 < 2 * n / d := by
      have hd' := (Finset.mem_filter.mp hd).1
      exact Nat.div_pos (by have := Nat.divisor_le hd'; omega) (Nat.pos_of_mem_divisors hd')
    have hp' : 0 < ((2 * n / d : ℕ) : ℤ) := by exact_mod_cast hp
    omega

end MetaMathlibExt
