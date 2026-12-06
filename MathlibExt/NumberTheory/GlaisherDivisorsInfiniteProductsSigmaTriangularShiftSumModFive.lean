/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import MathlibExt.NumberTheory.ArithmeticFunction.FourTriangularNumbers
import MathlibExt.NumberTheory.TriangularRepresentationWindow
import Mathlib.RingTheory.PowerSeries.Expand


/-!
# Divisor sums over triangular shifts modulo five

The divisor sum over triangular shifts is congruent to one modulo five when its positive
index is five times a triangular number, and to zero otherwise. The proof uses Legendre's
four-triangular-numbers identity and Frobenius for a finite triangular generating series.

Source: Hartosh Singh Bal and Gaurav Bhatnagar, *Glaisher's Divisors and Infinite
Products*, Journal of Integer Sequences 27 (2024), Article 24.1.6, Theorem 23
(`jis-2024-24.1.6-thm-23`).
-/

open PowerSeries Finset
open scoped ArithmeticFunction.sigma

namespace MetaMathlibExt

@[expose] public section

/-- `σ(m)` as an integer. -/
local notation "σ₁" m:max => ((σ 1 m : ℕ) : ℤ)

private theorem coeff_finite_triangular_pow (n k m : ℕ) :
    coeff m ((∑ j : Fin (n + 1), (X : PowerSeries (ZMod 5)) ^
      (j.val * (j.val + 1) / 2)) ^ k) =
      (Fintype.card {t : Fin k → Fin (n + 1) //
        (∑ i, (t i).val * ((t i).val + 1) / 2) = m} : ZMod 5) := by
  rw [Fintype.sum_pow, map_sum]
  simp only [Finset.prod_pow_eq_pow_sum, coeff_X_pow]
  simp [Fintype.card_subtype, eq_comm]

private theorem coeff_finite_triangular_four (n m : ℕ) (hm : m ≤ n) :
    coeff m ((∑ j : Fin (n + 1), (X : PowerSeries (ZMod 5)) ^
      (j.val * (j.val + 1) / 2)) ^ 4) = (σ 1 (2 * m + 1) : ZMod 5) := by
  have bound (t : Fin 4 → Fin (n + 1))
      (ht : (∑ i, (t i).val * ((t i).val + 1) / 2) = m) (i : Fin 4) :
      (t i).val < m + 1 := by
    have hterm : (t i).val * ((t i).val + 1) / 2 ≤ m := by
      rw [← ht]
      exact single_le_sum (f := fun j : Fin 4 => (t j).val * ((t j).val + 1) / 2)
        (fun j _ => Nat.zero_le _) (mem_univ i)
    have hp : (t i).val * ((t i).val + 1) < (m + 1) * 2 :=
      (Nat.div_lt_iff_lt_mul (by decide)).mp (by omega)
    nlinarith [Nat.le_mul_self (t i).val]
  let e : {t : Fin 4 → Fin (n + 1) //
      (∑ i, (t i).val * ((t i).val + 1) / 2) = m} ≃
      {t : Fin 4 → Fin (m + 1) //
        (∑ i, (t i).val * ((t i).val + 1) / 2) = m} :=
    { toFun := fun t => ⟨fun i => ⟨(t.val i).val, bound t.val t.property i⟩,
        by simpa using t.property⟩
      invFun := fun t => ⟨fun i => ⟨(t.val i).val,
        (t.val i).isLt.trans_le (Nat.add_le_add_right hm 1)⟩, by simpa using t.property⟩
      left_inv := by
        intro t
        apply Subtype.ext
        funext i
        apply Fin.ext
        rfl
      right_inv := by
        intro t
        apply Subtype.ext
        funext i
        apply Fin.ext
        rfl }
  rw [coeff_finite_triangular_pow, Fintype.card_congr e,
    four_triangular_numbers_eq_divisor_sum, ArithmeticFunction.sigma_one_apply]

private theorem coeff_finite_triangular_five (n : ℕ) :
    coeff n ((∑ j : Fin (n + 1), (X : PowerSeries (ZMod 5)) ^
      (j.val * (j.val + 1) / 2)) ^ 5) =
      ∑ j ∈ range (n + 1), (σ 1 (2 * n + 1 - j * (j + 1)) : ZMod 5) := by
  rw [show 5 = 4 + 1 from rfl, pow_succ', sum_mul, map_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j hj => ?_
  have heven : 2 * (j.val * (j.val + 1) / 2) = j.val * (j.val + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self j.val)
  by_cases h : j.val * (j.val + 1) / 2 ≤ n
  · rw [coeff_X_pow_mul', ite_eq_left h, coeff_finite_triangular_four n _ (Nat.sub_le ..)]
    congr 2
    omega
  · rw [coeff_X_pow_mul', ite_eq_right h]
    have hz : 2 * n + 1 - j.val * (j.val + 1) = 0 := by omega
    simp [hz]

private theorem coeff_finite_triangular (n m : ℕ) (hm : m ≤ n) :
    coeff m (∑ j : Fin (n + 1), (X : PowerSeries (ZMod 5)) ^
      (j.val * (j.val + 1) / 2)) = ((coeff m triangularThetaSeries : ℤ) : ZMod 5) := by
  have hfilter : (range (n + 1)).filter (fun j => m = j * (j + 1) / 2) =
      (range (m + 1)).filter (fun j => j * (j + 1) / 2 = m) := by
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hj, he⟩
      have hp : j * (j + 1) < (m + 1) * 2 :=
        (Nat.div_lt_iff_lt_mul (by decide)).mp (by omega)
      exact ⟨by nlinarith [Nat.le_mul_self j], he.symm⟩
    · rintro ⟨hj, he⟩
      exact ⟨by omega, he.symm⟩
  rw [map_sum]
  rw [Fin.sum_univ_eq_sum_range (f := fun j : ℕ =>
    coeff m ((X : PowerSeries (ZMod 5)) ^ (j * (j + 1) / 2)))]
  simp only [coeff_X_pow, triangularThetaSeries, coeff_mk, Int.cast_natCast]
  have hc : (∑ j ∈ range (n + 1), if m = j * (j + 1) / 2 then (1 : ℕ) else 0) =
      ((range (m + 1)).filter fun j => j * (j + 1) / 2 = m).card := by
    rw [sum_boole, hfilter]
    rfl
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
    congrArg (fun k : ℕ => (k : ZMod 5)) hc

open Classical in
/-- **A congruence modulo 5 for divisor sums over triangular shifts.** Let $\sigma$ be the
sum-of-divisors function, with $\sigma(r) = 0$ for $r \le 0$. For every integer $n \ge 1$, the sum
$\sum_{j=0}^{n} \sigma\bigl(2n + 1 - j(j+1)\bigr)$ is congruent to $1$ modulo $5$ if
$n = 5k(k+1)/2$ for some integer $k \ge 0$, and to $0$ modulo $5$ otherwise.

Source: Hartosh Singh Bal and Gaurav Bhatnagar, *Glaisher's Divisors and Infinite
Products*, Journal of Integer Sequences 27 (2024), Article 24.1.6, Theorem 23
(`jis-2024-24.1.6-thm-23`). -/
public theorem sigma_triangular_shift_sum_mod_five (n : ℕ) (hn : 0 < n) :
    ∑ j ∈ Finset.range (n + 1), σ₁ (2 * n + 1 - j * (j + 1)) ≡
      (if ∃ k : ℕ, 5 * k * (k + 1) / 2 = n then 1 else 0) [ZMOD 5] := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ 5).mp
  push_cast
  rw [← coeff_finite_triangular_five]
  have hpow (f : PowerSeries (ZMod 5)) : f ^ 5 = expand 5 (by decide) f := by
    simpa only [ZMod.card] using (FiniteField.PowerSeries.expand_card f).symm
  rw [hpow, coeff_expand]
  have hscale (k : ℕ) : 5 * k * (k + 1) / 2 = 5 * (k * (k + 1) / 2) := by
    rw [Nat.mul_assoc, Nat.mul_div_assoc 5 (Nat.even_mul_succ_self k).two_dvd]
  by_cases h5 : 5 ∣ n
  · rw [ite_eq_left h5,
      coeff_finite_triangular n (n / 5) (Nat.div_lt_self hn (by decide)).le,
      coeff_triangularThetaSeries]
    have hiff : (∃ k : ℕ, 5 * k * (k + 1) / 2 = n) ↔
        n / 5 ∈ (range (n / 5 + 1)).image (fun k => k * (k + 1) / 2) := by
      constructor
      · rintro ⟨k, hk⟩
        rw [hscale] at hk
        have he : k * (k + 1) / 2 = n / 5 := by omega
        have hp : k * (k + 1) < (n / 5 + 1) * 2 :=
          (Nat.div_lt_iff_lt_mul (by decide)).mp (by omega)
        exact mem_image.mpr ⟨k, mem_range.mpr (by nlinarith [Nat.le_mul_self k]), he⟩
      · rintro h
        obtain ⟨k, hk, he⟩ := mem_image.mp h
        refine ⟨k, ?_⟩
        rw [hscale, he]
        exact Nat.mul_div_cancel' h5
    simp only [hiff, Int.cast_ite, Int.cast_one, Int.cast_zero]
  · rw [ite_eq_right h5]
    have hnot : ¬ ∃ k : ℕ, 5 * k * (k + 1) / 2 = n := by
      rintro ⟨k, hk⟩
      rw [hscale] at hk
      exact h5 (hk ▸ dvd_mul_right 5 (k * (k + 1) / 2))
    simp [hnot]

end
end MetaMathlibExt
