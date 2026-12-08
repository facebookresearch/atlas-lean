/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Binomial
public import MathlibExt.Combinatorics.Enumerative.ArndtCompositions
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Alternating sum and recurrence for Arndt compositions

For `m ≥ 0` with `h = ⌊m / 2⌋` and `K = n - m - h`, the number `a(n, m)` of Arndt compositions
of `n` with `m` parts is the alternating convolution
`∑_{ℓ = 0}^{K} C(m + ℓ - 1, ℓ) C(n - m - ℓ - 1, K - ℓ) (-1)^{K - ℓ}` when `m + h ≤ n`, and `0`
otherwise; moreover `a(n, m) = a(n - 1, m) + a(n - 2, m) - a(n - 3, m) + a(n - 3, m - 2)` for
`n ≥ 3` and `m ≥ 2`
(`MetaMathlibExt.arndtCompositionCount_eq_alternating_sum_and_recurrence`).

As in the paper, the proof extracts coefficients of a generating function. Removing the leading
descending pair gives `A_{m+2} = P A_m` in `ℤ⟦X⟧`, where `A_m = ∑ₙ a(n, m) xⁿ` and
`P = ∑ₛ ⌊(s - 1) / 2⌋ xˢ = x³ / ((1 - x)² (1 + x))`. Hence
`A_m = x^(m + h) (1 - x)^{-m} (1 + x)^{-h}`; the alternating sum is the convolution of the
coefficients of the last two factors, and the recurrence is the coefficient form of
`(1 - x - x² + x³) A_m = x³ A_{m-2}`.

## References

* Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions Approach*,
  INTEGERS 24 (2024), Article A35 (arXiv:2311.15388), Theorem 2.
-/

namespace MetaMathlibExt

namespace arndtCompositionCount_eq_alternating_sum_and_recurrence

open Finset PowerSeries

/-- The generating function `∑ₙ a(n, m) xⁿ` of Arndt compositions with `m` parts, over `ℤ`. -/
private noncomputable def partsSeries (m : ℕ) : PowerSeries ℤ :=
  mk fun n ↦ ((arndtCompositionCount (fun _ => True) n m : ℕ) : ℤ)

/-- The series `∑ₙ xⁿ = 1 / (1 - x)`, over `ℤ`. -/
private noncomputable def geomSeries : PowerSeries ℤ :=
  mk 1

/-- The series `∑ₙ (-1)ⁿ xⁿ = 1 / (1 + x)`, over `ℤ`. -/
private noncomputable def negSeries : PowerSeries ℤ :=
  mk fun j ↦ (-1 : ℤ) ^ j

/-- The series `∑ₛ ⌊(s - 1) / 2⌋ xˢ` counting descending pairs `(a, b)`, `a > b ≥ 1`, by weight. -/
private noncomputable def pairSeries : PowerSeries ℤ :=
  mk fun s ↦ (((s - 1) / 2 : ℕ) : ℤ)

private lemma partsSeries_add_two (k : ℕ) :
    partsSeries (k + 2) = pairSeries * partsSeries k := by
  ext n
  simp only [partsSeries, pairSeries, coeff_mul, coeff_mk, arndtCompositionCount_add_two,
    Nat.cast_sum, Nat.cast_mul]

-- The hockey-stick identity over `range`, from Mathlib's `Nat.sum_range_add_choose`; for
-- `h = 0`, truncated subtraction gives `C(i - 1, i) = [i = 0]`.
private lemma sum_range_choose (h k : ℕ) :
    ∑ i ∈ range (k + 1), (i + h - 1).choose i = (k + h).choose k := by
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · rw [show k + 0 = k by omega, Nat.choose_self, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      exact Nat.choose_eq_zero_of_lt (by omega)
    · intro h0
      simp at h0
  · obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    have hterm : ∀ i ∈ range (k + 1), (i + (h' + 1) - 1).choose i = (i + h').choose h' := by
      intro i _
      rw [show i + (h' + 1) - 1 = i + h' by omega, Nat.choose_symm_add]
    rw [Finset.sum_congr rfl hterm, Nat.sum_range_add_choose,
      show k + (h' + 1) = k + h' + 1 by omega]
    exact Nat.choose_symm_of_eq_add (show k + h' + 1 = (h' + 1) + k by omega)

private lemma coeff_geomSeries_pow (d j : ℕ) :
    coeff j (geomSeries ^ d) = ((((j + d - 1).choose j : ℕ)) : ℤ) := by
  cases d with
  | zero =>
    rcases j with _ | j
    · rw [pow_zero, coeff_one, ite_eq_left rfl, show (0 + 0 - 1 : ℕ) = 0 by omega,
        Nat.choose_zero_right, Nat.cast_one]
    · rw [pow_zero, coeff_one, ite_eq_right (by omega), show j + 1 + 0 - 1 = j by omega,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j), Nat.cast_zero]
  | succ d =>
    have h : geomSeries ^ (d + 1) =
        (mk fun n => Nat.choose (d + n) d : PowerSeries ℤ) :=
      PowerSeries.mk_one_pow_eq_mk_choose_add ℤ d
    rw [h, coeff_mk, show j + (d + 1) - 1 = d + j by omega, Nat.choose_symm_add]

private lemma coeff_negSeries_pow (h j : ℕ) :
    coeff j (negSeries ^ h) = (-1 : ℤ) ^ j * ((((j + h - 1).choose j : ℕ)) : ℤ) := by
  induction h generalizing j with
  | zero =>
    rcases j with _ | j
    · rw [pow_zero, coeff_one, ite_eq_left rfl, pow_zero, show (0 + 0 - 1 : ℕ) = 0 by omega,
        Nat.choose_zero_right, Nat.cast_one, mul_one]
    · rw [pow_zero, coeff_one, ite_eq_right (by omega), show j + 1 + 0 - 1 = j by omega,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j), Nat.cast_zero, mul_zero]
  | succ h ih =>
    rw [pow_succ, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum : (∑ k ∈ range (j + 1), (-1 : ℤ) ^ j * ((((k + h - 1).choose k : ℕ)) : ℤ)) =
        (-1 : ℤ) ^ j * ((((j + (h + 1) - 1).choose j : ℕ)) : ℤ) := by
      rw [← Finset.mul_sum, ← Nat.cast_sum, sum_range_choose,
        show j + (h + 1) - 1 = j + h by omega]
    refine (Finset.sum_congr rfl fun k hk => ?_).trans hsum
    rw [Finset.mem_range] at hk
    rw [ih]
    simp only [negSeries, coeff_mk]
    have hkj : k + (j - k) = j := by omega
    calc ((-1 : ℤ) ^ k * ((((k + h - 1).choose k : ℕ)) : ℤ)) * (-1 : ℤ) ^ (j - k)
        = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ (j - k)) * ((((k + h - 1).choose k : ℕ)) : ℤ) := by
          ring
      _ = (-1 : ℤ) ^ j * ((((k + h - 1).choose k : ℕ)) : ℤ) := by rw [← pow_add, hkj]

-- `Ring.choose` with upper index `h + ℓ - 1` is the ordinary binomial coefficient.
-- (Repeated from the private `ringChoose_add_sub_one` in
-- `MathlibExt/Combinatorics/Enumerative/ArndtPositiveSum.lean`, which is not exported.)
private lemma ringChoose_add_sub_one (h ℓ : ℕ) :
    Ring.choose ((h : ℤ) + ℓ - 1) ℓ = ((((ℓ + h - 1).choose ℓ : ℕ)) : ℤ) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · rw [show (h : ℤ) + ℓ - 1 = ((ℓ + h - 1 : ℕ) : ℤ) by omega, Ring.choose_natCast]

-- The alternating convolution giving the pair weights: each step negates the previous sum
-- and adds the new last term.
private lemma alternating_pair_sum (t : ℕ) :
    ∑ k ∈ range (t + 1), (((k + 1 : ℕ)) : ℤ) * (-1 : ℤ) ^ (t - k) =
      ((((t + 2) / 2 : ℕ)) : ℤ) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hterm : ∀ k ∈ range (t + 1),
        ((k + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (t + 1 - k) =
          -(((k + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (t - k)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h : t + 1 - k = (t - k) + 1 := by omega
      rw [h, pow_succ]
      ring
    have hlast : ((t + 1 + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (t + 1 - (t + 1)) =
        ((t + 2 : ℕ) : ℤ) := by
      rw [show t + 1 - (t + 1) = 0 by omega, pow_zero, mul_one]
    calc (∑ k ∈ range (t + 1 + 1), ((k + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (t + 1 - k))
        = (∑ k ∈ range (t + 1), -(((k + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (t - k))) +
          ((t + 2 : ℕ) : ℤ) := by
          rw [sum_range_succ, Finset.sum_congr rfl hterm, hlast]
      _ = -((((t + 2) / 2 : ℕ)) : ℤ) + ((t + 2 : ℕ) : ℤ) := by
          rw [Finset.sum_neg_distrib, ih]
      _ = ((((t + 1 + 2) / 2 : ℕ)) : ℤ) := by omega

private lemma coeff_geomSq_mul_neg (t : ℕ) :
    coeff t (geomSeries ^ 2 * negSeries) = ((((t + 2) / 2 : ℕ)) : ℤ) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_geomSeries_pow, negSeries, coeff_mk]
  refine (Finset.sum_congr rfl fun k _hk => ?_).trans (alternating_pair_sum t)
  rw [show k + 2 - 1 = k + 1 by omega, Nat.choose_succ_self_right]

private lemma pairSeries_eq : pairSeries = X ^ 3 * (geomSeries ^ 2 * negSeries) := by
  ext s
  rw [coeff_X_pow_mul']
  split_ifs with hs
  · rw [coeff_geomSq_mul_neg]
    simp only [pairSeries, coeff_mk]
    congr 1
    omega
  · simp only [pairSeries, coeff_mk]
    have hs0 : (s - 1) / 2 = 0 := by omega
    rw [hs0, Nat.cast_zero]

private lemma negSeries_mul : negSeries * (1 + X) = 1 := by
  ext n
  simp only [mul_add, mul_one, map_add, negSeries, coeff_mk, coeff_one]
  rcases n with _ | n
  · simp [coeff_zero_mul_X]
  · rw [coeff_succ_mul_X]
    simp only [coeff_mk, ite_eq_right (show ¬ n + 1 = 0 by omega)]
    rw [pow_succ]
    ring

private lemma pairSeries_mul : pairSeries * (1 - X - X ^ 2 + X ^ 3) = X ^ 3 := by
  have hD : (1 : PowerSeries ℤ) - X - X ^ 2 + X ^ 3 = (1 - X) ^ 2 * (1 + X) := by ring
  have hgeom : geomSeries * (1 - X) = 1 := PowerSeries.mk_one_mul_one_sub_eq_one ℤ
  have h1 : (geomSeries ^ 2 * negSeries) * ((1 - X) ^ 2 * (1 + X)) = 1 := by
    calc (geomSeries ^ 2 * negSeries) * ((1 - X) ^ 2 * (1 + X))
        = (geomSeries * (1 - X)) ^ 2 * (negSeries * (1 + X)) := by ring
      _ = 1 := by rw [hgeom, negSeries_mul, mul_one, one_pow]
  rw [pairSeries_eq, hD, mul_assoc, h1, mul_one]

private lemma partsSeries_eq (m : ℕ) :
    partsSeries m = X ^ (m + m / 2) * (geomSeries ^ m * negSeries ^ (m / 2)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 =>
      simp only [show (0 : ℕ) + 0 / 2 = 0 by omega, show (0 : ℕ) / 2 = 0 by omega,
        pow_zero, mul_one]
      ext n
      cases n <;> simp [partsSeries, arndtCompositionCount, coeff_one]
    | 1 =>
      simp only [show (1 : ℕ) + 1 / 2 = 1 by omega, show (1 : ℕ) / 2 = 0 by omega,
        pow_one, pow_zero, mul_one]
      ext n
      rcases n with _ | n <;>
        simp [partsSeries, geomSeries, arndtCompositionCount, Nat.antidiagonalTuple_one,
          Fin.forall_fin_one, filter_singleton, coeff_succ_X_mul]
    | k + 2 =>
      rw [partsSeries_add_two, ih k (by omega), pairSeries_eq,
        show k + 2 + (k + 2) / 2 = k + k / 2 + 3 by omega,
        show (k + 2) / 2 = k / 2 + 1 by omega]
      ring

end arndtCompositionCount_eq_alternating_sum_and_recurrence

open arndtCompositionCount_eq_alternating_sum_and_recurrence PowerSeries in
/-- **Alternating sum and recurrence for Arndt compositions.** Let $a(n, m)$ be the number of
Arndt compositions of $n$ with $m$ parts, and write $K = n - m - \lfloor m/2 \rfloor$. For all
$n, m \ge 0$: if $m + \lfloor m/2 \rfloor \le n$, then
$$a(n, m) = \sum_{\ell=0}^{K} \binom{m+\ell-1}{\ell} \binom{n-m-\ell-1}{K-\ell} (-1)^{K-\ell},$$
and otherwise $a(n, m) = 0$. Moreover, for all $n \ge 3$ and $m \ge 2$,
$a(n, m) = a(n-1, m) + a(n-2, m) - a(n-3, m) + a(n-3, m-2)$. The binomial coefficients are the
generalized ones, $\binom{r}{k} = r(r-1)\cdots(r-k+1)/k!$ for an integer $r$, so the upper
index $-1$ is allowed and $\binom{-1}{k} = (-1)^k$.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Theorem 2 (`integers-2024-A35-thm-2`). -/
public theorem arndtCompositionCount_eq_alternating_sum_and_recurrence :
    (∀ n m : ℕ, (arndtCompositionCount (fun _ => True) n m : ℤ) =
      if m + m / 2 ≤ n then
        ∑ ℓ ∈ Finset.range (n - m - m / 2 + 1),
          Ring.choose ((m : ℤ) + ℓ - 1) ℓ * Ring.choose ((n : ℤ) - m - ℓ - 1) (n - m - m / 2 - ℓ) *
            (-1) ^ (n - m - m / 2 - ℓ)
      else 0) ∧
    ∀ n m : ℕ, 3 ≤ n → 2 ≤ m →
      (arndtCompositionCount (fun _ => True) n m : ℤ) =
        arndtCompositionCount (fun _ => True) (n - 1) m +
          arndtCompositionCount (fun _ => True) (n - 2) m -
            arndtCompositionCount (fun _ => True) (n - 3) m +
              arndtCompositionCount (fun _ => True) (n - 3) (m - 2) := by
  constructor
  · intro n m
    have hc : (arndtCompositionCount (fun _ => True) n m : ℤ) = coeff n (partsSeries m) := by
      simp [partsSeries]
    rw [hc, partsSeries_eq, coeff_X_pow_mul']
    split_ifs with hle
    · rw [Nat.sub_sub n m (m / 2)]
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [coeff_geomSeries_pow, coeff_negSeries_pow]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [Finset.mem_range] at hℓ
      rw [← ringChoose_add_sub_one m ℓ]
      have hcast : (n - (m + m / 2) - ℓ) + m / 2 - 1 = n - m - ℓ - 1 := by omega
      rw [hcast]
      by_cases h0 : n - m - ℓ = 0
      · have hK0 : n - (m + m / 2) - ℓ = 0 := by omega
        rw [hK0]
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Ring.choose_zero_right,
          mul_one]
      · have h0' : 1 ≤ n - m - ℓ := by omega
        have hupper : (n : ℤ) - m - ℓ - 1 = ((n - m - ℓ - 1 : ℕ) : ℤ) := by omega
        rw [hupper, Ring.choose_natCast]
        ring
    · rfl
  · intro n m hn hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [show k + 2 - 2 = k by omega]
    have key : partsSeries (k + 2) * (1 - X - X ^ 2 + X ^ 3) = X ^ 3 * partsSeries k := by
      rw [partsSeries_add_two]
      calc pairSeries * partsSeries k * (1 - X - X ^ 2 + X ^ 3)
          = (pairSeries * (1 - X - X ^ 2 + X ^ 3)) * partsSeries k := by ring
        _ = X ^ 3 * partsSeries k := by rw [pairSeries_mul]
    have key' : partsSeries (k + 2) - partsSeries (k + 2) * X - partsSeries (k + 2) * X ^ 2 +
        partsSeries (k + 2) * X ^ 3 = X ^ 3 * partsSeries k := by
      have hdist : partsSeries (k + 2) * (1 - X - X ^ 2 + X ^ 3) =
          partsSeries (k + 2) - partsSeries (k + 2) * X - partsSeries (k + 2) * X ^ 2 +
            partsSeries (k + 2) * X ^ 3 := by ring
      rw [← hdist, key]
    have e1 : coeff n (partsSeries (k + 2) * X) = coeff (n - 1) (partsSeries (k + 2)) := by
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, coeff_succ_mul_X]
    have e2 : coeff n (partsSeries (k + 2) * X ^ 2) = coeff (n - 2) (partsSeries (k + 2)) := by
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
      rw [show t + 2 - 2 = t by omega, coeff_mul_X_pow]
    have e3 : coeff n (partsSeries (k + 2) * X ^ 3) = coeff (n - 3) (partsSeries (k + 2)) := by
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n - 3, by omega⟩
      rw [show t + 3 - 3 = t by omega, coeff_mul_X_pow]
    have e4 : coeff n (X ^ 3 * partsSeries k) = coeff (n - 3) (partsSeries k) := by
      rw [coeff_X_pow_mul', ite_eq_left hn]
    have hcongr := congrArg (coeff (R := ℤ) n) key'
    simp only [map_sub, map_add, e1, e2, e3, e4] at hcongr
    simp only [partsSeries, coeff_mk] at hcongr
    omega

end MetaMathlibExt
