/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Binomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.NumberTheory.WolstenholmeBinomialCongruence

/-!
# Binomial congruence with the coefficients `Cbar`

For a prime `p`, natural numbers `m, k` with `m + 1 < p`, and an integer `n`,
`ringChoose_mul_prime_sub_congr_cbar` bounds the valuation of the remainder after the
`Cbar` correction. The proof rearranges the finite difference correction in
`ringChoose_mul_prime_sub_congr_sum_d` and evaluates its endpoint sums by Vandermonde's
identity. If `Ring.choose n (m + 1)` vanishes, the remainder is exactly zero.

Source: Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial
Coefficients*, INTEGERS 26 (2026), Article A32, Lemma 4
(`integers-2026-A32-lem-4`).
-/

namespace MetaMathlibExt

open Finset

private theorem choose_transform (x : ℚ) (m : ℕ) (f : ℕ → ℚ) :
    ∑ l ∈ range (m + 1), Ring.choose x l *
      ∑ j ∈ range (l + 1), (-1 : ℚ) ^ (l - j) * (l.choose j : ℚ) * f j =
    ∑ j ∈ range (m + 1), Ring.choose x j * Ring.choose ((m : ℚ) - x) (m - j) * f j := by
  have hm (a : ℚ) (r : ℕ) :
      ∑ s ∈ range (r + 1), Ring.multichoose a s = Ring.multichoose (a + 1) r := by
    induction r with
    | zero => simp
    | succ r ih => rw [sum_range_succ, ih, Ring.multichoose_succ_succ, add_comm]
  have hr (a : ℚ) (r : ℕ) :
      (-1 : ℚ) ^ r * Ring.choose a r = Ring.multichoose (-a) r := by
    have h := Ring.choose_neg' (-a) r
    simp only [neg_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast,
      Int.cast_pow, Int.cast_neg, Int.cast_one] at h
    rw [h, ← mul_assoc, ← mul_pow]
    norm_num
  simp_rw [mul_sum]
  rw [← show ∑ j ∈ range (m + 1), ∑ l ∈ Ico j (m + 1),
      Ring.choose x l * ((-1 : ℚ) ^ (l - j) * (l.choose j : ℚ) * f j) =
      ∑ l ∈ range (m + 1), ∑ j ∈ range (l + 1),
      Ring.choose x l * ((-1 : ℚ) ^ (l - j) * (l.choose j : ℚ) * f j) by
    simpa only [Nat.Ico_zero_eq_range] using
      sum_Ico_Ico_comm 0 (m + 1) (fun j l =>
        Ring.choose x l * ((-1 : ℚ) ^ (l - j) * (l.choose j : ℚ) * f j))]
  apply sum_congr rfl
  intro j hj
  have hjm : j ≤ m := by have := mem_range.mp hj; omega
  calc
    _ = ∑ l ∈ Ico j (m + 1),
        Ring.choose x j * Ring.multichoose ((j : ℚ) - x) (l - j) * f j := by
      apply sum_congr rfl
      intro l hl
      have h := Ring.choose_smul_choose x (mem_Ico.mp hl).1
      simp only [nsmul_eq_mul] at h
      calc
        _ = ((l.choose j : ℚ) * Ring.choose x l) *
            ((-1 : ℚ) ^ (l - j) * f j) := by ring
        _ = _ := by
          rw [h]
          rw [show Ring.choose x j * Ring.choose (x - j) (l - j) *
              ((-1 : ℚ) ^ (l - j) * f j) =
              Ring.choose x j * ((-1 : ℚ) ^ (l - j) * Ring.choose (x - j) (l - j)) * f j by ring,
            hr, neg_sub]
    _ = Ring.choose x j * Ring.multichoose ((j : ℚ) - x + 1) (m - j) * f j := by
      rw [sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel_left]
      rw [show m + 1 - j = m - j + 1 by omega]
      simp_rw [mul_assoc]
      rw [← mul_sum, ← sum_mul, hm]
    _ = _ := by
      rw [Ring.multichoose_eq]
      have ha : (j : ℚ) - x + 1 + (m - j : ℕ) - 1 = (m : ℚ) - x := by
        rw [Nat.cast_sub hjm]
        ring
      rw [ha]
private theorem choose_endpoint_sums (x : ℚ) (m k : ℕ) :
    (∑ j ∈ range (m + 1),
      Ring.choose x j * Ring.choose ((m : ℚ) - x) (m - j) * Ring.choose (x - j) k =
      Ring.choose x k * Ring.choose ((m : ℚ) - k) m) ∧
    (∑ j ∈ range (m + 1),
      Ring.choose x j * Ring.choose ((m : ℚ) - x) (m - j) *
        (if j ≤ k then Ring.choose (x - j) (k - j) else 0) =
      Ring.choose x k * Ring.choose ((k : ℚ) + m - x) m) := by
  have hv (a b : ℚ) :
      ∑ j ∈ range (m + 1), Ring.choose a j * Ring.choose b (m - j) =
        Ring.choose (a + b) m := by
    simpa only [Nat.sum_antidiagonal_eq_sum_range_succ_mk] using
      (Ring.add_choose_eq m (Commute.all a b)).symm
  constructor
  · calc
      _ = Ring.choose x k * ∑ j ∈ range (m + 1),
          Ring.choose (x - k) j * Ring.choose ((m : ℚ) - x) (m - j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        have h₁ := Ring.choose_smul_choose x (Nat.le_add_right j k)
        have h₂ := Ring.choose_smul_choose x (Nat.le_add_left k j)
        simp only [nsmul_eq_mul, Nat.add_sub_cancel_left, Nat.add_sub_cancel] at h₁ h₂
        rw [Nat.choose_symm_add] at h₁
        calc
          _ = (Ring.choose x j * Ring.choose (x - j) k) *
              Ring.choose ((m : ℚ) - x) (m - j) := by ring
          _ = _ := by rw [← h₁, h₂]; ring
      _ = _ := by rw [hv, show x - k + ((m : ℚ) - x) = (m : ℚ) - k by ring]
  · calc
      _ = Ring.choose x k * ∑ j ∈ range (m + 1),
          Ring.choose (k : ℚ) j * Ring.choose ((m : ℚ) - x) (m - j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        by_cases hj : j ≤ k
        · rw [ite_eq_left hj, Ring.choose_natCast]
          have h := Ring.choose_smul_choose x hj
          simp only [nsmul_eq_mul] at h
          calc
            _ = (Ring.choose x j * Ring.choose (x - j) (k - j)) *
                Ring.choose ((m : ℚ) - x) (m - j) := by ring
            _ = _ := by rw [← h]; ring
        · simp [hj, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : k < j)]
      _ = _ := by rw [hv, show (k : ℚ) + ((m : ℚ) - x) = (k : ℚ) + m - x by ring]
private theorem correction_sum (x : ℚ) (p m k : ℕ) :
    (∑ l ∈ Icc 1 m, Ring.choose x l * ∑ j ∈ range (l + 1),
      (-1 : ℚ) ^ (l - j) * (l.choose j : ℚ) *
        ∑ i ∈ range (j + 1), if i ≤ k then
          Ring.choose ((j * p : ℕ) : ℚ) (i * p) * Ring.choose (x - j) (k - i) else 0) =
    (Ring.choose ((m : ℚ) - k) m + Ring.choose ((k : ℚ) + m - x) m +
      (-1 : ℚ) ^ (m + 1) * Ring.choose (x - 1) m - 1) * Ring.choose x k +
    ∑ j ∈ Icc 1 m, ∑ i ∈ Ico 1 j,
      Ring.choose x j * Ring.choose ((m : ℚ) - x) (m - j) *
        (if i ≤ k then Ring.choose (x - j) (k - i) else 0) *
          Ring.choose ((j * p : ℕ) : ℚ) (i * p) := by
  let B (j : ℕ) := Ring.choose x j * Ring.choose ((m : ℚ) - x) (m - j)
  let F (j i : ℕ) := if i ≤ k then
    Ring.choose ((j * p : ℕ) : ℚ) (i * p) * Ring.choose (x - j) (k - i) else 0
  let c (j : ℕ) := ∑ i ∈ range (j + 1), F j i
  let I (j : ℕ) := ∑ i ∈ Ico 1 j,
    B j * (if i ≤ k then Ring.choose (x - j) (k - i) else 0) *
      Ring.choose ((j * p : ℕ) : ℚ) (i * p)
  have hi (j : ℕ) : B j * ∑ i ∈ Ico 1 j, F j i = I j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [F]
    by_cases h : i ≤ k
    · simp only [ite_eq_left h]
      ring
    · simp [h]
  have hs (j : ℕ) : B j * c j = B j * Ring.choose (x - j) k +
      B j * (if j ≤ k then Ring.choose (x - j) (k - j) else 0) + I j -
        (if j = 0 then B 0 * Ring.choose x k else 0) := by
    by_cases hj : j = 0
    · subst j
      simp [c, F, I]
    · have hj1 : 1 ≤ j := by omega
      have hsplit := sum_range_add_sum_Ico (F j) (show 1 ≤ j + 1 by omega)
      rw [sum_range_one, sum_Ico_succ_top hj1] at hsplit
      have hzero : F j 0 = Ring.choose (x - j) k := by
        simp [F]
      have htop : F j j = if j ≤ k then Ring.choose (x - j) (k - j) else 0 := by
        simp only [F, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, one_mul]
      change B j * (∑ i ∈ range (j + 1), F j i) = _
      rw [← hsplit, mul_add, mul_add, hi, hzero, htop, ite_eq_right hj, sub_zero]
      ring
  obtain ⟨ha, hb⟩ := choose_endpoint_sums x m k
  change (∑ j ∈ range (m + 1), B j * Ring.choose (x - j) k) = _ at ha
  change (∑ j ∈ range (m + 1), B j *
    (if j ≤ k then Ring.choose (x - j) (k - j) else 0)) = _ at hb
  have htotal : (∑ j ∈ range (m + 1), B j * c j) =
      Ring.choose x k * Ring.choose ((m : ℚ) - k) m +
      Ring.choose x k * Ring.choose ((k : ℚ) + m - x) m +
      (∑ j ∈ range (m + 1), I j) - B 0 * Ring.choose x k := by
    have h := sum_congr rfl (fun j (_ : j ∈ range (m + 1)) => hs j)
    simp only [sum_sub_distrib, sum_add_distrib] at h
    rw [ha, hb] at h
    simpa using h
  have hB : B 0 = (-1 : ℚ) ^ m * Ring.choose (x - 1) m := by
    dsimp only [B]
    rw [Ring.choose_zero_right, one_mul, Nat.sub_zero,
      show (m : ℚ) - x = -(x - m) by ring, Ring.choose_neg]
    simp only [Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [show x - (m : ℚ) + m - 1 = x - 1 by ring]
  have hc : c 0 = Ring.choose x k := by simp [c, F]
  have hI : I 0 = 0 := by simp [I]
  have hIcc : Ico 1 (m + 1) = Icc 1 m := Ico_succ_right_eq_Icc 1 m
  have hd := sum_range_add_sum_Ico (fun l => Ring.choose x l *
    ∑ j ∈ range (l + 1), (-1 : ℚ) ^ (l - j) * (l.choose j : ℚ) * c j)
    (show 1 ≤ m + 1 by omega)
  simp only [Nat.zero_add, sum_range_one, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
    one_mul, Ring.choose_zero_right, hc, hIcc] at hd
  have hinner := sum_range_add_sum_Ico I (show 1 ≤ m + 1 by omega)
  simp only [sum_range_one, hI, zero_add, hIcc] at hinner
  have ht := choose_transform x m c
  change _ = ∑ j ∈ range (m + 1), B j * c j at ht
  rw [htotal, hB, ← hinner, ← hd] at ht
  change (∑ l ∈ Icc 1 m, Ring.choose x l *
    ∑ j ∈ range (l + 1), (-1 : ℚ) ^ (l - j) * (l.choose j : ℚ) * c j) =
    (Ring.choose ((m : ℚ) - k) m + Ring.choose ((k : ℚ) + m - x) m +
      (-1 : ℚ) ^ (m + 1) * Ring.choose (x - 1) m - 1) * Ring.choose x k +
    ∑ j ∈ Icc 1 m, I j
  rw [pow_succ]
  linear_combination ht

/-- **Congruence for $\binom{np}{kp}$ with the coefficients $\bar C_{ji}$.** Let $p$ be a prime,
let $m$ and $k$ be natural numbers with $m + 1 < p$, and let $n$ be an integer. For an integer
$x$ and a natural number $r$ write $\binom{x}{r} = x(x-1)\cdots(x-r+1)/r!$, and set
$\binom{x}{r} = 0$ for negative $r$. Let
$$\bar C_{00} = \left( \binom{m-k}{m} + \binom{k+m-n}{m} + (-1)^{m+1} \binom{n-1}{m} - 1 \right)
\binom{n}{k},$$
let $\bar C_{ji} = \binom{n}{j} \binom{m-n}{m-j} \binom{n-j}{k-i}$, and let
$$X = \binom{np}{kp} - \binom{n}{k} - \bar C_{00} -
\sum_{1 \le i < j \le m} \bar C_{ji} \binom{jp}{ip}.$$
Then either $X = 0$, or $\binom{n}{m+1} \ne 0$ and
$v_p(X) \ge m + 1 + v_p\big(\binom{n}{m+1}\big)$, where $v_p$ is the $p$-adic valuation on
$\mathbb{Q}$. With $v_p(0) = \infty$ this says $X \equiv 0 \pmod{p^{m+1+v_p(\binom{n}{m+1})}}$.

Source: Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial
Coefficients*, INTEGERS 26 (2026), Article A32, Lemma 4
(`integers-2026-A32-lem-4`). -/
public theorem ringChoose_mul_prime_sub_congr_cbar (p m k : ℕ) (n : ℤ) (hp : p.Prime)
    (hmp : m + 1 < p) :
    let C : ℤ → ℕ → ℚ := fun x r => ((Ring.choose x r : ℤ) : ℚ)
    let C00 : ℚ :=
      (C ((m : ℤ) - k) m + C ((k : ℤ) + m - n) m + (-1) ^ (m + 1) * C (n - 1) m - 1) * C n k
    let Cbar : ℕ → ℕ → ℚ := fun j i =>
      C n j * C ((m : ℤ) - n) (m - j) * (if i ≤ k then C (n - j) (k - i) else 0)
    let X : ℚ := C (n * p) (k * p) - C n k -
      (C00 + ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Ico 1 j, Cbar j i * C ((j * p : ℕ) : ℤ) (i * p))
    X = 0 ∨ (C n (m + 1) ≠ 0 ∧
      ((m + 1 : ℕ) : ℤ) + padicValRat p (C n (m + 1)) ≤ padicValRat p X)
    := by
  intro C C00 Cbar X
  have hmap (z : ℤ) (r : ℕ) : ((Ring.choose z r : ℤ) : ℚ) = Ring.choose (z : ℚ) r :=
    Ring.map_choose (Int.castRingHom ℚ) z r
  have h := ringChoose_mul_prime_sub_congr_sum_d p m k n hp hmp
  dsimp only at h
  simp only [hmap, Int.cast_sub, Int.cast_natCast, Int.cast_mul] at h
  rw [correction_sum] at h
  simpa only [X, C00, Cbar, C, hmap, Int.cast_sub, Int.cast_add,
    Int.cast_mul, Int.cast_natCast, Int.cast_one] using h

end MetaMathlibExt
