/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.NumberTheory.LucasPolytopicNumber
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.PellNumberSequence
import Mathlib.Data.Rat.Cast.CharZero
import MathlibExt.NumberTheory.LucasnomialSum
import MathlibExt.NumberTheory.PellNumberRecurrence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted difference of squared Lucas triangular numbers

For nondegenerate real Lucas parameters $(s,t)$ and every natural number $n$, the weighted
square difference between two consecutive Lucas triangular numbers follows from the column-two
Lucasnomial formula and the bracket recurrence. Summing these differences with weights
$t^{2(n-k)}$ for $1 \le k \le n$ gives the corresponding sum-of-cubes identity. The Fibonacci, Pell,
Jacobsthal and Mersenne specializations follow by identifying the corresponding recurrence.
The real $q$-specialization holds for $q \ne \pm 1$; at $q = 0$ only the last term contributes
when the sum is nonempty.
The weighted difference also gives a denominator-cleared formal generating function for the
squares, when the nondegenerate parameters have real roots with the prescribed sum and product.
A triangular system for quartic bracket monomials handles distinct and coincident roots alike.

## References

* Ronald Orozco López, *Simplicial d-Polytopic Numbers Defined on Lucas Sequences*,
  Journal of Integer Sequences 28 (2025), Article 25.5.6, pp. 1–19,
  Theorem 4, equation (6) (p. 9), Theorem 5, equations (7) and (8) (pp. 9–10),
  Corollary 6 (p. 10), and Theorem 10 (p. 14, generating function).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Orozco/oroz2.pdf
* S. Ole Warnaar, *On the q-analogue of the sum of cubes*, Electronic Journal of
  Combinatorics 11 (2004), Note N13, pp. 1–2, equation (2), as cited for the $q$-identity.
* For Theorem 10, the argument uses the paper's weighted difference (Theorem 4) and algebraic
  elimination instead of its iterated Lucas derivatives. The coefficient step follows the method
  of `shiftedLucasSeries_step` in `MathlibExt.NumberTheory.LucasnomialSum`.
-/

namespace MetaMathlibExt

/-- **Weighted difference of consecutive squared Lucas triangular numbers.** Let $(s, t)$ be
nondegenerate Lucas parameters, with Lucas brackets $\{n\}_{s,t}$ and Lucasnomial coefficients
$\binom{n}{k}_{s,t}$. For every natural number $n$,
$$\binom{n+2}{2}_{s,t}^{2} - t^2 \binom{n+1}{2}_{s,t}^{2} =
\frac{\{n+2\}_{s,t} + t \{n\}_{s,t}}{s} \{n+1\}_{s,t}^{3}.$$

Source: Ronald Orozco López, *Simplicial d-Polytopic Numbers Defined on Lucas Sequences*,
Journal of Integer Sequences 28 (2025), Article 25.5.6, Theorem 4
(`jis-2025-25.5.6-thm-4`). -/
public theorem lucasTriangular_sq_sub_sq (P : LucasParameters) (n : ℕ) :
    lucasnomial P (n + 2) 2 ^ 2 - P.t ^ 2 * lucasnomial P (n + 1) 2 ^ 2 =
      (lucasBracket P (n + 2) + P.t * lucasBracket P n) / P.s * lucasBracket P (n + 1) ^ 3 := by
  obtain ⟨hzero, hone⟩ := lucasBracket_zero_one P
  have htwo : lucasBracket P 2 = P.s := by
    simpa only [zero_add, hzero, hone, mul_one, mul_zero, add_zero] using lucasBracket_add_two P 0
  rw [lucasnomial_succ_two P (n + 1), lucasnomial_succ_two P n, htwo]
  field_simp [P.s_ne_zero]
  rw [lucasBracket_add_two P n]
  ring

/-- **Weighted sum of cubes of Lucas brackets.** Let $(s, t)$ be nondegenerate Lucas parameters,
with Lucas brackets $\{n\}_{s,t}$ and Lucasnomial coefficients $\binom{n}{k}_{s,t}$. For every
natural number $n$,
$$\sum_{k=1}^{n} t^{2(n-k)} \frac{\{k+1\}_{s,t} + t \{k-1\}_{s,t}}{s} \{k\}_{s,t}^{3} =
\binom{n+1}{2}_{s,t}^{2}.$$

Source: Ronald Orozco López, *Simplicial d-Polytopic Numbers Defined on Lucas Sequences*,
Journal of Integer Sequences 28 (2025), Article 25.5.6, Theorem 5
(`jis-2025-25.5.6-thm-5`). -/
public theorem sum_cubes_eq_lucasTriangular_sq (P : LucasParameters) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, P.t ^ (2 * (n - k)) *
        ((lucasBracket P (k + 1) + P.t * lucasBracket P (k - 1)) / P.s) * lucasBracket P k ^ 3 =
      lucasnomial P (n + 1) 2 ^ 2 := by
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty,
      lucasnomial_eq_zero_of_lt P (by decide : 0 + 1 < 2)]
    norm_num
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hsum :
        (∑ k ∈ Finset.Icc 1 n, P.t ^ (2 * (n + 1 - k)) *
          ((lucasBracket P (k + 1) + P.t * lucasBracket P (k - 1)) / P.s) *
            lucasBracket P k ^ 3) =
        P.t ^ 2 * (∑ k ∈ Finset.Icc 1 n, P.t ^ (2 * (n - k)) *
          ((lucasBracket P (k + 1) + P.t * lucasBracket P (k - 1)) / P.s) *
            lucasBracket P k ^ 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn := (Finset.mem_Icc.mp hk).2
      rw [show 2 * (n + 1 - k) = 2 + 2 * (n - k) by omega, pow_add]
      ring
    rw [hsum, ih]
    simp only [Nat.sub_self, Nat.mul_zero, pow_zero, one_mul, Nat.add_sub_cancel]
    linear_combination -lucasTriangular_sq_sub_sq P n

private theorem bracket_eq_of_recurrence {s t : ℝ} {f g : ℕ → ℝ}
    (h₀ : f 0 = g 0) (h₁ : f 1 = g 1)
    (hf : ∀ j, f (j + 2) = s * f (j + 1) + t * f j)
    (hg : ∀ j, g (j + 2) = s * g (j + 1) + t * g j) (j : ℕ) : f j = g j := by
  induction j using Nat.twoStepInduction with
  | zero => exact h₀
  | one => exact h₁
  | more j hj hj' => rw [hf, hg, hj, hj']

private theorem sum_cubes_of_recurrence {s t : ℝ} {f : ℕ → ℝ}
    (hs : s ≠ 0) (ht : t ≠ 0) (h₀ : f 0 = 0) (h₁ : f 1 = 1)
    (hf : ∀ j, f (j + 2) = s * f (j + 1) + t * f j)
    (hnz : ∀ j, j ≠ 0 → f j ≠ 0) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (t ^ 2) ^ (n - k) * (f (k + 1) + t * f (k - 1)) * f k ^ 3) =
      f n ^ 2 * f (n + 1) ^ 2 / s := by
  obtain ⟨b₀, b₁, hb⟩ := lucasBracketAux_recurrence s t
  have haux := bracket_eq_of_recurrence (b₀.trans h₀.symm) (b₁.trans h₁.symm) hb hf
  let P : LucasParameters := ⟨s, t, hs, ht, fun j hj => haux j ▸ hnz j hj⟩
  obtain ⟨c₀, c₁⟩ := lucasBracket_zero_one P
  have hc : ∀ j, lucasBracket P j = f j :=
    bracket_eq_of_recurrence (c₀.trans h₀.symm) (c₁.trans h₁.symm) (lucasBracket_add_two P) hf
  have htwo : f 2 = s := by simpa [h₀, h₁] using hf 0
  have h := sum_cubes_eq_lucasTriangular_sq P n
  rw [lucasnomial_succ_two, hc, hc, hc, htwo] at h
  simp only [hc, pow_mul] at h
  have hsum : (∑ k ∈ Finset.Icc 1 n,
      (t ^ 2) ^ (n - k) * ((f (k + 1) + t * f (k - 1)) / s) * f k ^ 3) =
      (∑ k ∈ Finset.Icc 1 n, (t ^ 2) ^ (n - k) * (f (k + 1) + t * f (k - 1)) * f k ^ 3) / s := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum] at h
  field_simp at h ⊢
  linear_combination h

private theorem positive_of_recurrence {s t : ℝ} {f : ℕ → ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (h₀ : f 0 = 0) (h₁ : f 1 = 1)
    (hf : ∀ j, f (j + 2) = s * f (j + 1) + t * f j) (j : ℕ) : 0 < f (j + 1) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [h₁]
  | one => simpa [h₀, h₁] using hs.trans_eq (by rw [hf 0, h₀, h₁, mul_one, mul_zero, add_zero])
  | more j hj hj' =>
    rw [show j + 2 + 1 = (j + 1) + 2 by omega, hf]
    exact add_pos_of_pos_of_nonneg (mul_pos hs hj') (mul_nonneg ht hj.le)

private theorem sum_cubes_of_positive_recurrence {s t : ℝ} {f : ℕ → ℝ}
    (hs : 0 < s) (ht : 0 < t) (h₀ : f 0 = 0) (h₁ : f 1 = 1)
    (hf : ∀ j, f (j + 2) = s * f (j + 1) + t * f j) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (t ^ 2) ^ (n - k) * (f (k + 1) + t * f (k - 1)) * f k ^ 3) =
      f n ^ 2 * f (n + 1) ^ 2 / s :=
  sum_cubes_of_recurrence hs.ne' ht.ne' h₀ h₁ hf (by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    exact (positive_of_recurrence hs ht.le h₀ h₁ hf j).ne') n

private theorem q_power_ne_one {q : ℝ} (h₁ : q ≠ 1) (h₂ : q ≠ -1) {j : ℕ} (hj : j ≠ 0) :
    q ^ j ≠ 1 := by
  intro h
  rcases (pow_eq_one_iff_of_ne_zero hj).mp h with h | ⟨h, _⟩
  · exact h₁ h
  · exact h₂ h

private theorem sum_cubes_q (n : ℕ) (q : ℝ) (h₁ : q ≠ 1) (h₂ : q ≠ -1) :
    ∑ k ∈ Finset.Icc 1 n, q ^ (2 * (n - k)) * ((1 - q ^ (2 * k)) / (1 - q ^ 2)) *
        ((1 - q ^ k) / (1 - q)) ^ 2 =
      ((1 - q ^ (n + 1)) * (1 - q ^ n) / ((1 - q) * (1 - q ^ 2))) ^ 2 := by
  by_cases hq : q = 0
  · subst q
    cases n with
    | zero => norm_num
    | succ n =>
      rw [Finset.sum_eq_single (n + 1)]
      · norm_num [zero_pow (show n + 1 ≠ 0 by omega), zero_pow (show n + 1 + 1 ≠ 0 by omega),
          zero_pow (show 2 * (n + 1) ≠ 0 by omega)]
      · intro k hk hkn
        have hlt := lt_of_le_of_ne (Finset.mem_Icc.mp hk).2 hkn
        rw [zero_pow (by omega : 2 * (n + 1 - k) ≠ 0), zero_mul, zero_mul]
      · simp
  have hm : 1 - q ≠ 0 := sub_ne_zero.mpr h₁.symm
  have hp : 1 + q ≠ 0 := by intro h; apply h₂; linarith
  have hs : 1 - q ^ 2 ≠ 0 := sub_ne_zero.mpr (q_power_ne_one h₁ h₂ (by decide)).symm
  let f : ℕ → ℝ := fun j => (1 - q ^ j) / (1 - q)
  have h := sum_cubes_of_recurrence (f := f) hp (neg_ne_zero.mpr hq)
    (by simp [f]) (by simp [f, hm]) (fun j => by
      dsimp [f]
      rw [pow_succ q (j + 1), pow_succ q j]
      field_simp
      ring) (fun j hj => div_ne_zero (sub_ne_zero.mpr (q_power_ne_one h₁ h₂ hj).symm) hm) n
  have hsum : (∑ k ∈ Finset.Icc 1 n,
      ((-q) ^ 2) ^ (n - k) * (f (k + 1) + -q * f (k - 1)) * f k ^ 3) =
      (1 + q) * (∑ k ∈ Finset.Icc 1 n,
        q ^ (2 * (n - k)) * ((1 - q ^ (2 * k)) / (1 - q ^ 2)) * f k ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : 0 < k := (Finset.mem_Icc.mp hk).1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk'.ne'
    rw [neg_sq, ← pow_mul, show j + 1 - 1 = j by omega]
    dsimp [f]
    rw [pow_mul q 2 (j + 1), pow_succ (q ^ 2) j, ← pow_mul, Nat.mul_comm 2 j, pow_mul,
      pow_succ q (j + 1), pow_succ q j]
    field_simp
    ring
  rw [hsum] at h
  apply (mul_right_inj' hp).mp
  rw [h]
  dsimp [f]
  field_simp
  ring

/-- **Sum-of-cubes identities for Fibonacci, Pell, Jacobsthal and Mersenne numbers.** Let $F_n$
be the Fibonacci numbers, $P_n$ the Pell numbers, and $J_n$ the Jacobsthal numbers, that is, the
Lucas sequence $U(1, -2)$, with $J_0 = 0$, $J_1 = 1$ and $J_{n+2} = J_{n+1} + 2 J_n$. For every
natural number $n$,
$$\sum_{k=1}^{n} (F_{k+1} + F_{k-1}) F_k^3 = F_n^2 F_{n+1}^2,$$
$$\sum_{k=1}^{n} (P_{k+1} + P_{k-1}) P_k^3 = \tfrac{1}{2} P_n^2 P_{n+1}^2,$$
$$\sum_{k=1}^{n} 4^{n-k} (J_{k+1} + 2 J_{k-1}) J_k^3 = J_n^2 J_{n+1}^2,$$
$$\sum_{k=1}^{n} 4^{n-k} (2^k + 1) (2^k - 1)^3 = \tfrac{1}{3} (2^n - 1)^2 (2^{n+1} - 1)^2,$$
and, for every real number $q$ with $q \ne 1$ and $q \ne -1$ (Warnaar's identity),
$$\sum_{k=1}^{n} q^{2(n-k)} \frac{1 - q^{2k}}{1 - q^2} \Big(\frac{1 - q^k}{1 - q}\Big)^2 =
\Big(\frac{(1 - q^{n+1}) (1 - q^n)}{(1 - q) (1 - q^2)}\Big)^2.$$

The numbers $2^k - 1$ are the Mersenne numbers, and the right side of the last identity is the
square of the Gaussian binomial coefficient $\binom{n+1}{2}_q$.

Source: Ronald Orozco López, *Simplicial d-Polytopic Numbers Defined on Lucas Sequences*,
Journal of Integer Sequences 28 (2025), Article 25.5.6, Corollary 6
(`jis-2025-25.5.6-cor-6`). -/
public theorem sum_cubes_specializations (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (Nat.fib (k + 1) + Nat.fib (k - 1)) * Nat.fib k ^ 3 =
        Nat.fib n ^ 2 * Nat.fib (n + 1) ^ 2 ∧
    (∑ k ∈ Finset.Icc 1 n, ((pellNumber (k + 1) + pellNumber (k - 1)) * pellNumber k ^ 3 : ℚ)) =
        1 / 2 * pellNumber n ^ 2 * pellNumber (n + 1) ^ 2 ∧
    ∑ k ∈ Finset.Icc 1 n, 4 ^ (n - k) *
        (lucasU ⟨1, -2, by decide⟩ (k + 1) + 2 * lucasU ⟨1, -2, by decide⟩ (k - 1)) *
          lucasU ⟨1, -2, by decide⟩ k ^ 3 =
        lucasU ⟨1, -2, by decide⟩ n ^ 2 * lucasU ⟨1, -2, by decide⟩ (n + 1) ^ 2 ∧
    (∑ k ∈ Finset.Icc 1 n, (4 ^ (n - k) * (2 ^ k + 1) * (2 ^ k - 1) ^ 3 : ℚ)) =
        1 / 3 * (2 ^ n - 1) ^ 2 * (2 ^ (n + 1) - 1) ^ 2 ∧
    ∀ q : ℝ, q ≠ 1 → q ≠ -1 →
      ∑ k ∈ Finset.Icc 1 n, q ^ (2 * (n - k)) * ((1 - q ^ (2 * k)) / (1 - q ^ 2)) *
          ((1 - q ^ k) / (1 - q)) ^ 2 =
        ((1 - q ^ (n + 1)) * (1 - q ^ n) / ((1 - q) * (1 - q ^ 2))) ^ 2 := by
  have hf := sum_cubes_of_positive_recurrence (s := 1) (t := 1)
    (f := fun j => (Nat.fib j : ℝ)) (by norm_num) (by norm_num) (by simp) (by simp)
    (fun j => by simp [Nat.fib_add_two, add_comm]) n
  have hp := sum_cubes_of_positive_recurrence (s := 2) (t := 1)
    (f := fun j => (pellNumber j : ℝ)) (by norm_num) (by norm_num)
    (by simp [pellNumber_initial.1]) (by simp [pellNumber_initial.2])
    (fun j => by simp [pellNumber_succ_succ]) n
  let J : LucasSequenceParams := ⟨1, -2, by decide⟩
  have hj := sum_cubes_of_positive_recurrence (s := 1) (t := 2)
    (f := fun j => (lucasU J j : ℝ)) (by norm_num) (by norm_num)
    (by simp [lucasU_zero]) (by simp [lucasU_one]) (fun j => by
      rw [lucasU_add_two]
      change (((1 : ℤ) * lucasU J (j + 1) - (-2) * lucasU J j : ℤ) : ℝ) = _
      push_cast
      ring) n
  refine ⟨?_, ?_, ?_, ?_, sum_cubes_q n⟩
  · simp only [one_pow, one_mul, div_one] at hf
    exact_mod_cast hf
  · simp only [one_pow, one_mul] at hp
    have h : (∑ k ∈ Finset.Icc 1 n,
        ((pellNumber (k + 1) + pellNumber (k - 1)) * pellNumber k ^ 3 : ℝ)) =
        1 / 2 * pellNumber n ^ 2 * pellNumber (n + 1) ^ 2 := by
      rw [hp]
      ring
    apply Rat.cast_injective (α := ℝ)
    change (Rat.castHom ℝ) _ = (Rat.castHom ℝ) _
    simpa only [map_sum, map_mul, map_add, map_sub, map_pow, map_div₀,
      map_one, map_ofNat, map_natCast] using h
  · norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num, one_mul, div_one] at hj
    exact_mod_cast hj
  · have hm := sum_cubes_of_recurrence (s := 3) (t := -2)
      (f := fun j => (2 : ℝ) ^ j - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun j => by rw [pow_succ (2 : ℝ) (j + 1), pow_succ (2 : ℝ) j]; ring)
      (fun j hj' => sub_ne_zero.mpr (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hj').ne') n
    have he : (∑ k ∈ Finset.Icc 1 n, (4 ^ (n - k) * (2 ^ k + 1) * (2 ^ k - 1) ^ 3 : ℝ)) =
        (2 ^ n - 1) ^ 2 * (2 ^ (n + 1) - 1) ^ 2 / 3 := by
      rw [← hm]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : 0 < k := (Finset.mem_Icc.mp hk).1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk'.ne'
      rw [show j + 1 - 1 = j by omega, pow_succ (2 : ℝ) (j + 1), pow_succ (2 : ℝ) j]
      norm_num only [show (-2 : ℝ) ^ 2 = 4 by norm_num]
      ring
    have h : (∑ k ∈ Finset.Icc 1 n, (4 ^ (n - k) * (2 ^ k + 1) * (2 ^ k - 1) ^ 3 : ℝ)) =
        1 / 3 * (2 ^ n - 1) ^ 2 * (2 ^ (n + 1) - 1) ^ 2 := by
      rw [he]
      ring
    apply Rat.cast_injective (α := ℝ)
    change (Rat.castHom ℝ) _ = (Rat.castHom ℝ) _
    simpa only [map_sum, map_mul, map_add, map_sub, map_pow, map_div₀,
      map_one, map_ofNat, map_natCast] using h

section

open PowerSeries

/- Multiplication by `1 - a * X` leaves the constant term and takes a weighted
first difference of the coefficients above it. -/
private theorem mk_mul_one_sub_C_mul_X (f : ℕ → ℝ) (a : ℝ) (g : PowerSeries ℝ)
    (h : ∀ n, f (n + 1) - a * f n = coeff n g) :
    mk f * (1 - C a * X) = C (f 0) + X * g := by
  ext n
  rw [mul_sub, mul_one, map_sub, map_add, ← mul_assoc]
  cases n with
  | zero => simp [coeff_zero_mul_X, coeff_zero_X_mul]
  | succ n =>
    simp only [coeff_succ_mul_X, coeff_mul_C, coeff_succ_X_mul, coeff_C, Nat.succ_ne_zero,
      ite_false, zero_add, coeff_mk]
    simpa only [mul_comm] using h n

/- Clearing the five factors on the series of a homogeneous quartic. Use the triangular
shift on the monomials in `u` and `v`, so coincident roots require no separate argument. -/
private theorem quarticSeries_mul_factors (a b : ℝ) (u v : ℕ → ℝ)
    (hu₀ : u 0 = 1) (hv₀ : v 0 = b)
    (hu : ∀ n, u (n + 1) = a * u n + v n) (hv : ∀ n, v (n + 1) = b * v n) :
    mk (fun n => (a - b) * u n ^ 4 + 2 * u n ^ 3 * v n) *
        ((1 - C (b ^ 4) * X) *
          ∏ k ∈ Finset.range 4, (1 - C (a ^ (4 - k) * b ^ k) * X)) =
      C (a + b) *
        (1 + C (a * b * (a ^ 2 + a * b + b ^ 2)) * X -
          C ((a ^ 2 + a * b + b ^ 2) * a ^ 3 * b ^ 3) * X ^ 2 - C (a ^ 6 * b ^ 6) * X ^ 3) := by
  let A : PowerSeries ℝ := C a
  let B : PowerSeries ℝ := C b
  let S (i : ℕ) : PowerSeries ℝ := mk fun n => u n ^ (4 - i) * v n ^ i
  let F (i : ℕ) : PowerSeries ℝ := 1 - A ^ (4 - i) * B ^ i * X
  have transfer (i : ℕ) (G : PowerSeries ℝ)
      (h : ∀ n, u (n + 1) ^ (4 - i) * v (n + 1) ^ i -
        (a ^ (4 - i) * b ^ i) * (u n ^ (4 - i) * v n ^ i) = coeff n G) :
      S i * F i = B ^ i + X * G := by
    simpa only [S, F, A, B, map_mul, map_pow, hu₀, hv₀, one_pow, one_mul] using
      mk_mul_one_sub_C_mul_X (fun n => u n ^ (4 - i) * v n ^ i)
        (a ^ (4 - i) * b ^ i) G h
  have steps :
      (S 0 * F 0 = B ^ 0 + X * (C 4 * A ^ 3 * S 1 + C 6 * A ^ 2 * S 2 +
        C 4 * A * S 3 + S 4)) ∧
      (S 1 * F 1 = B ^ 1 + X * (C 3 * A ^ 2 * B * S 2 + C 3 * A * B * S 3 + B * S 4)) ∧
      (S 2 * F 2 = B ^ 2 + X * (C 2 * A * B ^ 2 * S 3 + B ^ 2 * S 4)) ∧
      (S 3 * F 3 = B ^ 3 + X * (B ^ 3 * S 4)) ∧
      (S 4 * F 4 = B ^ 4 + X * 0) := by
    refine ⟨transfer 0 _ ?_, transfer 1 _ ?_, transfer 2 _ ?_, transfer 3 _ ?_, transfer 4 _ ?_⟩ <;>
      intro n <;>
      simp only [S, hu, hv, A, B, ← map_pow, ← map_mul, map_add, coeff_C_mul, coeff_mk,
        map_zero, Nat.reduceSub] <;>
      ring
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := steps
  -- Eliminate in reverse order; each numerator is obtained by substitution from the next ones.
  let N₄ := B ^ 4
  let N₃ := B ^ 3 * F 4 + X * B ^ 3 * N₄
  let N₂ := B ^ 2 * (F 3 * F 4) + X * (2 * A * B ^ 2 * N₃ + B ^ 2 * N₄ * F 3)
  let N₁ := B * (F 2 * F 3 * F 4) + X *
    (3 * A ^ 2 * B * N₂ + 3 * A * B * N₃ * F 2 + B * N₄ * F 2 * F 3)
  let N₀ := F 1 * F 2 * F 3 * F 4 + X *
    (4 * A ^ 3 * N₁ + 6 * A ^ 2 * N₂ * F 1 + 4 * A * N₃ * F 1 * F 2 + N₄ * F 1 * F 2 * F 3)
  simp only [map_ofNat, pow_zero, pow_one, mul_zero, add_zero] at h₀ h₁ h₂ h₃ h₄
  have hN₄ : S 4 * F 4 = N₄ := h₄
  have hN₃ : S 3 * (F 3 * F 4) = N₃ := by
    dsimp only [N₃]
    linear_combination F 4 * h₃ + X * B ^ 3 * hN₄
  have hN₂ : S 2 * (F 2 * F 3 * F 4) = N₂ := by
    dsimp only [N₂]
    linear_combination (F 3 * F 4) * h₂ + X * (2 * A * B ^ 2) * hN₃ + X * B ^ 2 * F 3 * hN₄
  have hN₁ : S 1 * (F 1 * F 2 * F 3 * F 4) = N₁ := by
    dsimp only [N₁]
    linear_combination (F 2 * F 3 * F 4) * h₁ + X * (3 * A ^ 2 * B) * hN₂ +
      X * (3 * A * B) * F 2 * hN₃ + X * B * F 2 * F 3 * hN₄
  have hN₀ : S 0 * (F 0 * F 1 * F 2 * F 3 * F 4) = N₀ := by
    dsimp only [N₀]
    linear_combination (F 1 * F 2 * F 3 * F 4) * h₀ + X * (4 * A ^ 3) * hN₁ +
      X * (6 * A ^ 2) * F 1 * hN₂ + X * (4 * A) * F 1 * F 2 * hN₃ + X * F 1 * F 2 * F 3 * hN₄
  have hser : mk (fun n => (a - b) * u n ^ 4 + 2 * u n ^ 3 * v n) =
      (A - B) * S 0 + 2 * S 1 := by
    ext n
    simp only [A, B, S, map_add, sub_mul, map_sub, coeff_C_mul, coeff_mk, Nat.reduceSub,
      pow_zero, pow_one, mul_one, ← map_ofNat C (2 : ℕ)]
    ring
  have hp : (1 - C (b ^ 4) * X) *
      (∏ k ∈ Finset.range 4, (1 - C (a ^ (4 - k) * b ^ k) * X)) =
      F 0 * F 1 * F 2 * F 3 * F 4 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, F, A, B, map_pow, map_mul,
      Nat.reduceSub, pow_zero, mul_one, one_mul]
    ring
  rw [hser, hp]
  calc
    _ = (A - B) * N₀ + 2 * F 0 * N₁ := by
      linear_combination (A - B) * hN₀ + 2 * F 0 * hN₁
    _ = _ := by
      simp only [N₀, N₁, N₂, N₃, N₄, F, A, B, map_add, map_pow, map_mul,
        Nat.reduceSub, pow_zero, pow_one]
      ring

/-- **Generating function of the squared Lucas triangular numbers.** Let $(s, t)$ be nondegenerate
Lucas parameters, with Lucas brackets $\{n\}_{s,t}$ and Lucasnomial coefficients
$\binom{n}{k}_{s,t}$, and let $\varphi$ and $\varphi'$ be real numbers with
$\varphi + \varphi' = s$ and $\varphi \varphi' = -t$. Then, as formal power series in $x$ with
real coefficients,
$$\Big(\sum_{n \ge 1} \binom{n+1}{2}_{s,t}^{2} x^n\Big) (1 - t^2 x) (1 - \varphi'^4 x)
\prod_{k=0}^{3} (1 - \varphi^{4-k} \varphi'^k x) = x + (\{4\}_{s,t} \varphi - \varphi^4) x^2 -
\{3\}_{s,t} \varphi^3 \varphi'^3 x^3 +
(\{3\}_{s,t} \varphi^7 \varphi'^3 - \{4\}_{s,t} \varphi^6 \varphi'^3) x^4.$$

This is the paper's quotient formula for $\sum_{n \ge 1} \binom{n+1}{2}_{s,t}^{2} x^n$ with the
denominator cleared; the paper writes the product over $k$ as $(\varphi^4 x; q)_4$ with
$q = \varphi' / \varphi$.

Source: Ronald Orozco López, *Simplicial d-Polytopic Numbers Defined on Lucas Sequences*,
Journal of Integer Sequences 28 (2025), Article 25.5.6, Theorem 10
(`jis-2025-25.5.6-thm-10`). -/
public theorem lucasTriangular_sq_generatingFunction (P : LucasParameters) (φ φ' : ℝ)
    (hsum : φ + φ' = P.s) (hprod : φ * φ' = -P.t) :
    PowerSeries.mk (fun n => if n = 0 then 0 else lucasnomial P (n + 1) 2 ^ 2) *
        ((1 - PowerSeries.C (P.t ^ 2) * PowerSeries.X) *
          (1 - PowerSeries.C (φ' ^ 4) * PowerSeries.X) *
          ∏ k ∈ Finset.range 4, (1 - PowerSeries.C (φ ^ (4 - k) * φ' ^ k) * PowerSeries.X)) =
      PowerSeries.X +
        PowerSeries.C (lucasBracket P 4 * φ - φ ^ 4) * PowerSeries.X ^ 2 -
        PowerSeries.C (lucasBracket P 3 * φ ^ 3 * φ' ^ 3) * PowerSeries.X ^ 3 +
        PowerSeries.C (lucasBracket P 3 * φ ^ 7 * φ' ^ 3 - lucasBracket P 4 * φ ^ 6 * φ' ^ 3) *
          PowerSeries.X ^ 4 := by
  let u (n : ℕ) := lucasBracket P (n + 1)
  let v (n : ℕ) := φ' ^ (n + 1)
  let G := mk (fun n => (φ - φ') * u n ^ 4 + 2 * u n ^ 3 * v n)
  let D := (1 - C (φ' ^ 4) * X) *
    ∏ k ∈ Finset.range 4, (1 - C (φ ^ (4 - k) * φ' ^ k) * X)
  let N := 1 + C (φ * φ' * (φ ^ 2 + φ * φ' + φ' ^ 2)) * X -
    C ((φ ^ 2 + φ * φ' + φ' ^ 2) * φ ^ 3 * φ' ^ 3) * X ^ 2 - C (φ ^ 6 * φ' ^ 6) * X ^ 3
  let f (n : ℕ) := if n = 0 then 0 else lucasnomial P (n + 1) 2 ^ 2
  have hu (n : ℕ) : u (n + 1) = φ * u n + v n :=
    lucasBracket_succ_of_roots P hsum hprod (n + 1)
  have hv (n : ℕ) : v (n + 1) = φ' * v n := pow_succ' φ' (n + 1)
  have hG : G * D = C P.s * N := by
    rw [← hsum]
    exact quarticSeries_mul_factors φ φ' u v (lucasBracket_zero_one P).2 (pow_one _) hu hv
  have ht : P.t = -(φ * φ') := by rw [hprod, neg_neg]
  have hdiff (n : ℕ) : f (n + 1) - P.t ^ 2 * f n = coeff n (C P.s⁻¹ * G) := by
    have hcoeff (j : ℕ) : f j = lucasnomial P (j + 1) 2 ^ 2 := by
      cases j with
      | zero =>
        rw [show f 0 = 0 by simp [f], lucasnomial_eq_zero_of_lt P (by decide : 0 + 1 < 2)]
        norm_num
      | succ j => simp only [f, Nat.succ_ne_zero, ite_false]
    rw [hcoeff, hcoeff, lucasTriangular_sq_sub_sq, coeff_C_mul]
    simp only [G, coeff_mk, u, v]
    rw [lucasBracket_succ_of_roots P hsum hprod (n + 1), ht, pow_succ φ' n,
      lucasBracket_succ_of_roots P hsum hprod n, div_eq_mul_inv]
    ring
  have hF : mk f * (1 - C (P.t ^ 2) * X) = X * (C P.s⁻¹ * G) := by
    simpa only [f, ite_true, map_zero, zero_add] using
      mk_mul_one_sub_C_mul_X f (P.t ^ 2) (C P.s⁻¹ * G) hdiff
  have h₁ : lucasBracket P 1 = 1 := (lucasBracket_zero_one P).2
  have h₂ : lucasBracket P 2 = φ + φ' := by
    simpa only [h₁, pow_one, mul_one] using lucasBracket_succ_of_roots P hsum hprod 1
  have h₃ : lucasBracket P 3 = φ ^ 2 + φ * φ' + φ' ^ 2 := by
    rw [lucasBracket_succ_of_roots P hsum hprod 2, h₂]
    ring
  have h₄ : lucasBracket P 4 = φ ^ 3 + φ ^ 2 * φ' + φ * φ' ^ 2 + φ' ^ 3 := by
    rw [lucasBracket_succ_of_roots P hsum hprod 3, h₃]
    ring
  calc
    _ = (mk f * (1 - C (P.t ^ 2) * X)) * D := by simp only [D, f, mul_assoc]
    _ = X * (C P.s⁻¹ * (G * D)) := by rw [hF]; simp only [mul_assoc]
    _ = X * N := by
      rw [hG, ← mul_assoc (C P.s⁻¹), ← map_mul, inv_mul_cancel₀ P.s_ne_zero, map_one, one_mul]
    _ = _ := by
      simp only [N, h₃, h₄, map_add, map_sub, map_mul, map_pow]
      ring

end

end MetaMathlibExt
