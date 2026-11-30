/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.LSeries.Convolution

/-!
# The local factor of a convolution with its Liouville twist

Let `u` satisfy `u 0 = 1`, `u 1 = t` and `u (k + 2) = t u (k + 1) - q u k`, so that
`∑_k u_k X^k = 1/(1 - tX + qX²)`; for the coefficients `u_k = a(p^k)` of a weight-two Hecke
eigenform at a prime `p` this is the local factor of `L(f, s)`. Then the coefficients
`w_k = ∑_{i + j = k} u_i (-1)^j u_j` of `1/((1 - tX + qX²)(1 + tX + qX²))` vanish for odd `k`, and
`w_{2m}` is the complete homogeneous sum `∑_{i ≤ m} A^i B^{m-i}` of `A`, `B` with
`A + B = t² - 2q`, `AB = q²`; so `|w_{2m}| ≤ (m + 1) r^m` when `|A|, |B| ≤ r`
(`MetaMathlibExt.liouvilleTwistLocalFactor_coeff`).

The local power series of a Dirichlet convolution at a prime `p` is the product of the local
power series of its factors (`MetaMathlibExt.powerSeries_mk_convolution_prime_pow`).

## Proof

`(1 - tX + qX²)(1 + tX + qX²) = 1 - (A + B) X² + AB X⁴`, so the power series
`W = ∑ w_k X^k` satisfies `w_{k+4} = (A + B) w_{k+2} - AB w_k`, with `w_0 = 1`, `w_1 = w_3 = 0`,
`w_2 = A + B`; the complete homogeneous sums satisfy the same recursion.

## Main results

* `MetaMathlibExt.liouvilleTwistLocalFactor_coeff`;
* `MetaMathlibExt.powerSeries_mk_convolution_prime_pow`.
-/

@[expose] public section

open PowerSeries
open scoped LSeries.notation

namespace MetaMathlibExt

namespace LiouvilleTwistLocalFactor

-- complete homogeneous sums `∑_{i ≤ m} A^i B^{m-i}`
private noncomputable def hsum (A B : ℂ) (m : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (m + 1), A ^ i * B ^ (m - i)

private theorem hsum_succ (A B : ℂ) (m : ℕ) : hsum A B (m + 1) = A * hsum A B m + B ^ (m + 1) := by
  unfold hsum
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show m + 1 - (i + 1) = m - i by omega]
  ring

private theorem hsum_rec (A B : ℂ) (m : ℕ) :
    hsum A B (m + 2) = (A + B) * hsum A B (m + 1) - A * B * hsum A B m := by
  rw [hsum_succ A B (m + 1), hsum_succ A B m]
  ring

private theorem norm_hsum_le (A B : ℂ) (r : ℝ) (hA : ‖A‖ ≤ r) (hB : ‖B‖ ≤ r) (m : ℕ) :
    ‖hsum A B m‖ ≤ (m + 1) * r ^ m := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hA
  unfold hsum
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (m + 1), ‖A ^ i * B ^ (m - i)‖
      ≤ ∑ i ∈ Finset.range (m + 1), r ^ m := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖A‖ ^ i * ‖B‖ ^ (m - i) ≤ r ^ i * r ^ (m - i) := by gcongr
          _ = r ^ m := by rw [← pow_add]; congr 1; omega
    _ = (m + 1) * r ^ m := by simp

private theorem local_conv (u : ℕ → ℂ) (t q A B : ℂ) (hu0 : u 0 = 1) (hu1 : u 1 = t)
    (hrec : ∀ k, u (k + 2) = t * u (k + 1) - q * u k) (hAB : A + B = t ^ 2 - 2 * q)
    (hAB' : A * B = q ^ 2) :
    (∀ m, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (2 * m + 1),
      u x.1 * ((-1) ^ x.2 * u x.2) = 0) ∧
    ∀ m, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (2 * m),
      u x.1 * ((-1) ^ x.2 * u x.2) = hsum A B m := by
  set U : PowerSeries ℂ := PowerSeries.mk u with hU
  set P : PowerSeries ℂ := 1 - C t * X + C q * X ^ 2 with hP
  have hUP : U * P = 1 := by
    ext k
    rw [hP, mul_add, mul_sub, mul_one, map_add, map_sub, coeff_one]
    rw [show U * (C t * X) = C t * (U * X ^ 1) by ring,
      show U * (C q * X ^ 2) = C q * (U * X ^ 2) by ring,
      coeff_C_mul, coeff_C_mul, coeff_mul_X_pow', coeff_mul_X_pow', hU]
    rcases k with _ | _ | k
    · simp [hu0]
    · simp [hu0, hu1]
    · simp only [coeff_mk, show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega, ite_true,
        show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, hrec,
        show k + 2 ≠ 0 by omega, ite_false]
      ring
  set V : PowerSeries ℂ := PowerSeries.mk (fun j => (-1 : ℂ) ^ j * u j) with hV
  set P' : PowerSeries ℂ := 1 + C t * X + C q * X ^ 2 with hP'
  have hVP : V * P' = 1 := by
    ext k
    rw [hP', mul_add, mul_add, mul_one, map_add, map_add, coeff_one]
    rw [show V * (C t * X) = C t * (V * X ^ 1) by ring,
      show V * (C q * X ^ 2) = C q * (V * X ^ 2) by ring,
      coeff_C_mul, coeff_C_mul, coeff_mul_X_pow', coeff_mul_X_pow', hV]
    rcases k with _ | _ | k
    · simp [hu0]
    · simp [hu0, hu1]
    · simp only [coeff_mk, show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega, ite_true,
        show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, hrec,
        show k + 2 ≠ 0 by omega, ite_false]
      ring
  set W : PowerSeries ℂ := U * V with hW
  set c2 : ℂ := 2 * q - t ^ 2
  set c4 : ℂ := q ^ 2
  have hQ : P * P' = 1 + C c2 * X ^ 2 + C c4 * X ^ 4 := by
    rw [hP, hP']
    simp only [c2, c4, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have hWQ : W * (1 + C c2 * X ^ 2 + C c4 * X ^ 4) = 1 := by
    rw [← hQ, hW]
    calc U * V * (P * P') = (U * P) * (V * P') := by ring
      _ = 1 := by rw [hUP, hVP, one_mul]
  have hWc : ∀ k, coeff k W =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, u x.1 * ((-1) ^ x.2 * u x.2) := by
    intro k
    rw [hW, coeff_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hV, hU, coeff_mk, coeff_mk]
  have hcoef : ∀ k, coeff k W + (if 2 ≤ k then c2 * coeff (k - 2) W else 0) +
      (if 4 ≤ k then c4 * coeff (k - 4) W else 0) = if k = 0 then 1 else 0 := by
    intro k
    have h := congrArg (coeff k) hWQ
    rw [mul_add, mul_add, mul_one, map_add, map_add,
      show W * (C c2 * X ^ 2) = C c2 * (W * X ^ 2) by ring,
      show W * (C c4 * X ^ 4) = C c4 * (W * X ^ 4) by ring, coeff_C_mul, coeff_C_mul,
      coeff_mul_X_pow', coeff_mul_X_pow', coeff_one] at h
    convert h using 2 <;> split_ifs <;> simp_all
  have hw0 : coeff 0 W = 1 := by simpa using hcoef 0
  have hw1 : coeff 1 W = 0 := by simpa using hcoef 1
  have hw2 : coeff 2 W = -c2 := by
    have := hcoef 2
    simp only [le_refl, ite_true, show ¬ (4 ≤ 2) by norm_num, ite_false, Nat.sub_self, hw0,
      show (2 : ℕ) ≠ 0 by norm_num, add_zero] at this
    linear_combination this
  have hw3 : coeff 3 W = 0 := by
    have := hcoef 3
    simp only [show 2 ≤ 3 by norm_num, ite_true, show ¬ (4 ≤ 3) by norm_num, ite_false,
      show (3 : ℕ) - 2 = 1 by norm_num, hw1, show (3 : ℕ) ≠ 0 by norm_num, add_zero,
      mul_zero] at this
    exact this
  have hrecW : ∀ k, coeff (k + 4) W = -c2 * coeff (k + 2) W - c4 * coeff k W := by
    intro k
    have := hcoef (k + 4)
    simp only [show 2 ≤ k + 4 by omega, show 4 ≤ k + 4 by omega, ite_true,
      show k + 4 - 2 = k + 2 by omega, show k + 4 - 4 = k by omega,
      show k + 4 ≠ 0 by omega, ite_false] at this
    linear_combination this
  have hodd : ∀ m, coeff (2 * m + 1) W = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases m with _ | _ | m
      · simpa using hw1
      · simpa using hw3
      · rw [show 2 * (m + 2) + 1 = (2 * m + 1) + 4 by ring, hrecW,
          show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, ih (m + 1) (by omega), ih m (by omega)]
        ring
  have heven : ∀ m, coeff (2 * m) W = hsum A B m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases m with _ | _ | m
      · simp [hw0, hsum]
      · rw [show 2 * (0 + 1) = 2 by ring, hw2]
        simp only [hsum, c2, Finset.sum_range_succ, Finset.sum_range_zero]
        simp
        linear_combination -hAB
      · rw [show 2 * (m + 2) = 2 * m + 4 by ring, hrecW,
          show 2 * m + 2 = 2 * (m + 1) by ring, ih (m + 1) (by omega), ih m (by omega),
          hsum_rec]
        simp only [c2, c4]
        rw [hAB, hAB']
        ring
  exact ⟨fun m => by rw [← hWc]; exact hodd m, fun m => by rw [← hWc]; exact heven m⟩

-- `(f ⍟ g)(p^k) = ∑_{i + j = k} f(p^i) g(p^j)`.
private theorem convolution_prime_pow (f g : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f ⍟ g) (p ^ k) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, f (p ^ x.1) * g (p ^ x.2) := by
  rw [LSeries.convolution_def]
  simp only
  rw [Nat.sum_divisorsAntidiagonal (fun i j => f i * g j), Nat.divisors_prime_pow hp,
    Finset.sum_map, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div hi' hp.pos]

end LiouvilleTwistLocalFactor

open LiouvilleTwistLocalFactor

-- The local factor of a convolution with its Liouville twist: for `t, q, A, B ∈ ℂ` and `r ∈ ℝ`
-- with `A + B = t² - 2q`, `AB = q²`, `|A|, |B| ≤ r`, and `u` with `u 0 = 1`, `u 1 = t`,
-- `u (k + 2) = t u (k + 1) - q u k`, the coefficients `w_k = ∑_{i + j = k} u_i (-1)^j u_j` of
-- `1/((1 - tX + qX²)(1 + tX + qX²))` vanish for odd `k` and satisfy `|w_{2m}| ≤ (m + 1) r^m`.
theorem liouvilleTwistLocalFactor_coeff (u : ℕ → ℂ) (t q A B : ℂ) (r : ℝ) (hu0 : u 0 = 1)
    (hu1 : u 1 = t) (hrec : ∀ k, u (k + 2) = t * u (k + 1) - q * u k)
    (hAB : A + B = t ^ 2 - 2 * q) (hAB' : A * B = q ^ 2) (hA : ‖A‖ ≤ r) (hB : ‖B‖ ≤ r) :
    (∀ m : ℕ, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (2 * m + 1),
      u x.1 * ((-1) ^ x.2 * u x.2) = 0) ∧
    ∀ m : ℕ, ‖∑ x ∈ Finset.HasAntidiagonal.antidiagonal (2 * m),
      u x.1 * ((-1) ^ x.2 * u x.2)‖ ≤ ((m : ℝ) + 1) * r ^ m := by
  obtain ⟨hodd, heven⟩ := local_conv u t q A B hu0 hu1 hrec hAB hAB'
  exact ⟨hodd, fun m => by rw [heven m]; exact norm_hsum_le A B r hA hB m⟩

-- The local power series of a Dirichlet convolution at a prime `p`:
-- `∑_k (f ⍟ g)(p^k) X^k = (∑_k f(p^k) X^k) (∑_k g(p^k) X^k)`.
theorem powerSeries_mk_convolution_prime_pow (f g : ℕ → ℂ) {p : ℕ} (hp : p.Prime) :
    PowerSeries.mk (fun k => (f ⍟ g) (p ^ k)) =
      PowerSeries.mk (fun k => f (p ^ k)) * PowerSeries.mk (fun k => g (p ^ k)) := by
  ext k
  rw [coeff_mk, coeff_mul, convolution_prime_pow f g hp k]
  simp [coeff_mk]

end MetaMathlibExt
