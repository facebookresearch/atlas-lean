/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Padics.FibonacciFiveAdicValuation
import MathlibExt.NumberTheory.Recurrences.LucasParityDivisibility
import MathlibExt.NumberTheory.Recurrences.LucasCompanionSquare
import Mathlib.Analysis.Real.Sqrt

/-!
# A quadratic equation in the companion Lucas sequence

Classifies the solutions of `V_p k^2 + (V_p - 2) k - 1 = ± D^(p-q) V_p^2` over `ℚ`, where
`V` is the companion Lucas sequence with parameters `(x, -1)` for `x > 0`, `D = x^2 + 4`,
`p` is odd, `q` and `k` are positive, and the integer exponent `p - q` may be negative.
The only solutions `(p, q, k, x)` are `(1, 1, 1, 1)`, `(1, 1, 2, 1)` and `(1, 1, 2, 5)`.

Source: Benjamin Earp-Lynch, Simon Earp-Lynch, Omar Kihel and Puntani Pongsumpun,
*Extension of the Equation `Σ_{j=1}^k j F_j^p = F_n^q` to a Family of Lucas Sequences*, The
Fibonacci Quarterly 62 (2024), no. 3 (primary text: arXiv:2607.09105), Lemma 2.7.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem companion_pos (P : LucasSequenceParams) (hy : P.q = -1)
    (hx : 0 < P.p) (n : ℕ) : 0 < lucasV P n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucasV]
  | one => exact hx
  | more n ih₀ ih₁ =>
    rw [lucasV_add_two, hy]
    nlinarith [mul_pos hx ih₁]

private theorem companion_strictMono (P : LucasSequenceParams) (hy : P.q = -1)
    (hx : 0 < P.p) : StrictMono (fun n => lucasV P (n + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h₀ := companion_pos P hy hx n
  have h₁ := companion_pos P hy hx (n + 1)
  change lucasV P (n + 1) < lucasV P (n + 2)
  rw [lucasV_add_two, hy]
  nlinarith [mul_nonneg (show 0 ≤ P.p - 1 by omega) h₁.le]

private theorem companion_three_le (P : LucasSequenceParams) (hy : P.q = -1)
    (hx : 0 < P.p) {p : ℕ} (hp : 3 ≤ p) :
    P.p ^ 3 + 3 * P.p ≤ lucasV P p := by
  have h := (companion_strictMono P hy hx).monotone (show 2 ≤ p - 1 by omega)
  have he : lucasV P 3 = P.p ^ 3 + 3 * P.p := by simp [lucasV, hy]; ring
  simpa only [Nat.sub_add_cancel (show 1 ≤ p by omega), he] using h

private theorem quadratic_unit_power {v k : ℤ} (hv : 0 < v) (hk : 0 < k)
    (h : v * k ^ 2 + (v - 2) * k - 1 = v ^ 2 ∨
      v * k ^ 2 + (v - 2) * k - 1 = -(v ^ 2)) :
    (k = 1 ∧ v = 1) ∨ (k = 2 ∧ v = 1) ∨ (k = 2 ∧ v = 5) := by
  rcases h with h | h
  · let a := k ^ 2 + k - v
    have ha : v * a = 2 * k + 1 := by dsimp [a]; nlinarith [h]
    have ha₁ : 1 ≤ a := by
      by_contra hn
      have := mul_nonpos_of_nonneg_of_nonpos hv.le (show a ≤ 0 by omega)
      nlinarith
    have hvb : v ≤ 2 * k + 1 := by nlinarith
    have hab : a ≤ 2 * k + 1 := by
      have hv₁ : 1 ≤ v := by omega
      nlinarith
    have hk₃ : k ≤ 3 := by
      dsimp [a] at hab
      nlinarith
    interval_cases k <;> interval_cases v <;> norm_num at h <;> norm_num
  · have hkk : 0 ≤ k * (k - 1) := mul_nonneg hk.le (by omega)
    have hv₁ : 1 ≤ v := by omega
    have hprod : 0 ≤ (v - 1) * (k ^ 2 + k) :=
      mul_nonneg (by omega) (by positivity)
    have hvv : 1 ≤ v ^ 2 := by nlinarith
    have hk₁ : k = 1 := by nlinarith
    subst k
    have hv₁ : v = 1 := by nlinarith
    exact Or.inl ⟨rfl, hv₁⟩

private theorem nonnegative_exponent (P : LucasSequenceParams) (hy : P.q = -1)
    (hx : 0 < P.p) {p q : ℕ} (hp : Odd p) (a : ℤ)
    (h : (a : ℚ) = ((P.p : ℚ) ^ 2 + 4) ^ ((p : ℤ) - q) *
      (lucasV P p : ℚ) ^ 2 ∨
      (a : ℚ) = -(((P.p : ℚ) ^ 2 + 4) ^ ((p : ℤ) - q) *
        (lucasV P p : ℚ) ^ 2)) : q ≤ p := by
  by_contra hn
  have hpq : p < q := by omega
  let D : ℤ := P.p ^ 2 + 4
  have hD : 4 < D := by dsimp [D]; nlinarith
  have hD₀ : (D : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_trans (by norm_num) hD))
  have he : (p : ℤ) - q = -((q - p : ℕ) : ℤ) := by omega
  have hexp : ((P.p : ℚ) ^ 2 + 4) ^ ((p : ℤ) - q) = ((D : ℚ) ^ (q - p))⁻¹ := by
    rw [he, zpow_neg, zpow_natCast]
    norm_cast
  have hdvd : D ∣ lucasV P p ^ 2 := by
    have hd : D ∣ D ^ (q - p) := dvd_pow_self D (show q - p ≠ 0 by omega)
    rcases h with h | h
    · rw [hexp] at h
      have heq : a * D ^ (q - p) = lucasV P p ^ 2 := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        calc
          (a : ℚ) * (D : ℚ) ^ (q - p) =
              (((D : ℚ) ^ (q - p))⁻¹ * (lucasV P p : ℚ) ^ 2) *
                (D : ℚ) ^ (q - p) := by rw [h]
          _ = (lucasV P p : ℚ) ^ 2 := by field_simp
      rw [← heq]
      exact dvd_mul_of_dvd_right hd a
    · rw [hexp] at h
      have heq : (-a) * D ^ (q - p) = lucasV P p ^ 2 := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        have h' : (-a : ℚ) = ((D : ℚ) ^ (q - p))⁻¹ * (lucasV P p : ℚ) ^ 2 := by
          nlinarith [h]
        rw [h']
        field_simp
      rw [← heq]
      exact dvd_mul_of_dvd_right hd (-a)
  have hs := lucasV_sq_eq P p
  rw [hy, hp.neg_one_pow] at hs
  have hd₄ : D ∣ (4 : ℤ) := by
    have heq : lucasV P p ^ 2 + 4 = D * lucasU P p ^ 2 := by dsimp [D]; nlinarith [hs]
    have := dvd_sub (show D ∣ lucasV P p ^ 2 + 4 by rw [heq]; exact dvd_mul_right _ _) hdvd
    simpa using this
  have := Int.le_of_dvd (by norm_num : (0 : ℤ) < 4) hd₄
  omega

private theorem quadratic_size_bound {v k T : ℤ} (hv : 4 ≤ v) (hk : 0 < k)
    (h : v * k ^ 2 + (v - 2) * k - 1 = T * v ^ 2) :
    v * (v - 1) ^ 2 ≤ 128 * T := by
  let a := k ^ 2 + k - T * v
  have ha : v * a = 2 * k + 1 := by dsimp [a]; nlinarith [h]
  have ha₁ : 1 ≤ a := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ v by omega) (show a ≤ 0 by omega)
    nlinarith
  have heq : a ^ 2 * v ^ 2 = 4 * T * v + 4 * a + 1 := by
    nlinarith [sq_nonneg (v * a - (2 * k + 1))]
  have hdvd : v ∣ 4 * a + 1 := by
    use a ^ 2 * v - 4 * T
    nlinarith [heq]
  have hab : v ≤ 4 * a + 1 := Int.le_of_dvd (by omega) hdvd
  have hv₂ : 16 ≤ v ^ 2 := by nlinarith
  have haa : a ≤ a ^ 2 := by nlinarith
  have hl : 2 * (4 * a + 1) ≤ a ^ 2 * v ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ v ^ 2 - 16 by omega)]
  have ht : a ^ 2 * v ≤ 8 * T := by
    apply (mul_le_mul_iff_left₀ (show 0 < v by omega)).mp
    nlinarith [heq, hl]
  have hav : (v - 1) ^ 2 ≤ 16 * a ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left hav (show 0 ≤ v by omega)
  nlinarith [ht]

private theorem companion_polynomial_growth {u v x : ℤ} (hu : 1 ≤ u) (hx : 1 ≤ x)
    (hv : x * u ≤ v) : x ^ 3 * (u * (u - 1) ^ 2) ≤ v * (v - 1) ^ 2 := by
  have h₁ : x * (u - 1) ≤ v - 1 := by nlinarith
  have h₂ : (x * (u - 1)) ^ 2 ≤ (v - 1) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ v - 1 - x * (u - 1) by omega)
      (show 0 ≤ v - 1 + x * (u - 1) by nlinarith)]
  have h₃ := mul_le_mul hv h₂ (sq_nonneg (x * (u - 1))) (show 0 ≤ v by nlinarith)
  nlinarith [h₃]

private theorem companion_large_parameter (P : LucasSequenceParams) (hy : P.q = -1)
    (hx : 3 ≤ P.p) (n : ℕ) :
    128 * (P.p ^ 2 + 4) ^ (n + 2) <
      lucasV P (n + 3) * (lucasV P (n + 3) - 1) ^ 2 := by
  let D := P.p ^ 2 + 4
  have hx₀ : 0 < P.p := by omega
  have hD : 13 ≤ D := by dsimp [D]; nlinarith
  have hDx : D ≤ P.p ^ 3 := by
    dsimp [D]
    nlinarith [mul_nonneg (show 0 ≤ P.p - 3 by omega) (sq_nonneg P.p)]
  change 128 * D ^ (n + 2) < _
  induction n with
  | zero =>
    have hV : 2 * D + 10 ≤ lucasV P 3 := by
      have hpol := mul_nonneg (show 0 ≤ P.p - 3 by omega)
        (show 0 ≤ P.p ^ 2 + P.p + 6 by positivity)
      simp only [lucasV, hy]
      dsimp [D]
      nlinarith [hpol]
    have hg := companion_polynomial_growth (u := 2 * D + 10) (x := 1)
      (by omega) (by omega) (by simpa using hV)
    norm_num only [one_pow, one_mul] at hg
    norm_num only [Nat.zero_add]
    nlinarith [mul_nonneg (show 0 ≤ D - 2 by omega) (sq_nonneg D)]
  | succ n ih =>
    have hV : P.p * lucasV P (n + 3) ≤ lucasV P (n + 4) := by
      have hpos := companion_pos P hy hx₀ (n + 2)
      have hr := lucasV_add_two P (n + 2)
      rw [hy] at hr
      nlinarith [hr]
    have hu := companion_pos P hy hx₀ (n + 3)
    have hg := companion_polynomial_growth (by omega : 1 ≤ lucasV P (n + 3))
      (by omega : 1 ≤ P.p) hV
    have hd := mul_lt_mul_of_pos_left ih (show 0 < D by omega)
    have hf : 0 ≤ lucasV P (n + 3) * (lucasV P (n + 3) - 1) ^ 2 :=
      mul_nonneg hu.le (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right hDx hf
    change 128 * D ^ (n + 3) < _
    rw [pow_succ]
    nlinarith [hd, hmul, hg]

private theorem companion_fibonacci_growth (n : ℕ) :
    640 * ((n + 8 : ℕ) : ℤ) ^ 2 < lucasV fibonacciLucasParams (n + 8) *
      (lucasV fibonacciLucasParams (n + 8) - 1) ^ 2 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucasV, fibonacciLucasParams]
  | one => norm_num [lucasV, fibonacciLucasParams]
  | more n ih₀ ih₁ =>
    have hV := (companion_strictMono fibonacciLucasParams rfl (by decide)).monotone
      (show n + 7 ≤ n + 8 by omega)
    change lucasV fibonacciLucasParams (n + 8) ≤ lucasV fibonacciLucasParams (n + 9) at hV
    have hr := lucasV_add_two fibonacciLucasParams (n + 8)
    change lucasV fibonacciLucasParams (n + 10) = 1 * lucasV fibonacciLucasParams (n + 9) -
      (-1) * lucasV fibonacciLucasParams (n + 8) at hr
    simp only [one_mul, neg_one_mul, sub_neg_eq_add] at hr
    have hu := companion_pos fibonacciLucasParams rfl (by decide) (n + 8)
    have hg := companion_polynomial_growth (by omega : 1 ≤ lucasV fibonacciLucasParams (n + 8))
      (by omega : (1 : ℤ) ≤ 2) (show 2 * lucasV fibonacciLucasParams (n + 8) ≤
        lucasV fibonacciLucasParams (n + 10) by nlinarith [hV, hr])
    change 640 * ((n + 10 : ℕ) : ℤ) ^ 2 < lucasV fibonacciLucasParams (n + 10) *
      (lucasV fibonacciLucasParams (n + 10) - 1) ^ 2
    push_cast at ih₀ ⊢
    norm_num only [show (2 : ℤ) ^ 3 = 8 by norm_num] at hg
    nlinarith [hg, Int.natCast_nonneg n]

private theorem quadratic_ne_between {v k T t : ℤ} (hv : 2 ≤ v) (hk : 0 < k)
    (ht : 0 ≤ t) (hlo : v * t ^ 2 + (v - 2) * t - 1 < T * v ^ 2)
    (hhi : T * v ^ 2 < v * (t + 1) ^ 2 + (v - 2) * (t + 1) - 1) :
    v * k ^ 2 + (v - 2) * k - 1 ≠ T * v ^ 2 := by
  intro h
  by_cases hkt : k ≤ t
  · have hs := mul_nonneg (show 0 ≤ t - k by omega) (show 0 ≤ t + k by omega)
    nlinarith [mul_nonneg (show 0 ≤ v by omega) hs,
      mul_nonneg (show 0 ≤ v - 2 by omega) (show 0 ≤ t - k by omega)]
  · have hs := mul_nonneg (show 0 ≤ k - (t + 1) by omega) (show 0 ≤ k + (t + 1) by omega)
    nlinarith [mul_nonneg (show 0 ≤ v by omega) hs,
      mul_nonneg (show 0 ≤ v - 2 by omega) (show 0 ≤ k - (t + 1) by omega)]

private theorem companion_fibonacci_exponent {p r k : ℕ} (hp : Odd p) (hp₀ : 0 < p)
    (h : lucasV fibonacciLucasParams p * (k : ℤ) ^ 2 +
      (lucasV fibonacciLucasParams p - 2) * k - 1 =
        (5 : ℤ) ^ r * lucasV fibonacciLucasParams p ^ 2) :
    (5 : ℤ) ^ r ≤ 5 * (p : ℤ) ^ 2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let V := lucasV fibonacciLucasParams p
  let m := V * (2 * (k : ℤ) + 1) - 2
  have hs := lucasV_sq_eq fibonacciLucasParams p
  rw [show fibonacciLucasParams.q = -1 by rfl, hp.neg_one_pow,
    lucasU_fibonacciLucasParams] at hs
  change lucasV fibonacciLucasParams p ^ 2 = 5 * (Nat.fib p : ℤ) ^ 2 - 4 at hs
  have hm : m ^ 2 = 5 * (Nat.fib p : ℤ) ^ 2 + 4 * (5 : ℤ) ^ r * V ^ 3 := by
    dsimp [m, V]
    linear_combination 4 * lucasV fibonacciLucasParams p * h + hs
  have hV₀ : 0 < V := companion_pos fibonacciLucasParams rfl (by decide) p
  have hF₀ : (0 : ℚ) < Nat.fib p := by exact_mod_cast (Nat.fib_pos.mpr hp₀)
  have hV₅ : ¬ (5 : ℤ) ∣ V := by
    rintro ⟨a, ha⟩
    change V ^ 2 = 5 * (Nat.fib p : ℤ) ^ 2 - 4 at hs
    rw [ha] at hs
    have he : 5 * (5 * a ^ 2 - (Nat.fib p : ℤ) ^ 2) = -4 := by nlinarith [hs]
    omega
  have hvalV : padicValRat 5 (V : ℚ) = 0 := by
    rw [padicValRat.of_int]
    exact_mod_cast padicValInt.eq_zero_of_not_dvd hV₅
  have hvalF : padicValRat 5 (Nat.fib p : ℚ) = (padicValNat 5 p : ℤ) := by
    rw [padicValRat.of_nat, ← Nat.padicValNat_def]
    exact_mod_cast lengyel_fibonacci_five_adic p (by omega)
  have hval₅ : padicValRat 5 (5 : ℚ) = 1 := padicValRat.self (by decide)
  have hval₄ : padicValRat 5 (4 : ℚ) = 0 := by
    change padicValRat 5 ((4 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat]
    exact_mod_cast (multiplicity_eq_zero_of_not_dvd (by decide : ¬ (5 : ℕ) ∣ 4))
  have hr : r ≤ 2 * padicValNat 5 p + 1 := by
    by_contra hn
    have hval₁ : padicValRat 5 (5 * (Nat.fib p : ℚ) ^ 2) =
        1 + 2 * (padicValNat 5 p : ℤ) := by
      rw [padicValRat.mul (by norm_num) (pow_ne_zero _ hF₀.ne'),
        padicValRat.pow, hval₅, hvalF]
      norm_num
    have hVq : (V : ℚ) ≠ 0 := by exact_mod_cast hV₀.ne'
    have hval₂ : padicValRat 5 (4 * (5 : ℚ) ^ r * (V : ℚ) ^ 3) = (r : ℤ) := by
      rw [padicValRat.mul (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
        (pow_ne_zero _ hVq), padicValRat.mul (by norm_num) (pow_ne_zero _ (by norm_num)),
        padicValRat.pow, padicValRat.pow, hval₄, hval₅, hvalV]
      ring
    have hmq : (m : ℚ) ^ 2 = 5 * (Nat.fib p : ℚ) ^ 2 +
        4 * (5 : ℚ) ^ r * (V : ℚ) ^ 3 := by exact_mod_cast hm
    have hsum : 5 * (Nat.fib p : ℚ) ^ 2 + 4 * (5 : ℚ) ^ r * (V : ℚ) ^ 3 ≠ 0 := by
      have hVqpos : (0 : ℚ) < V := by exact_mod_cast hV₀
      positivity
    have hval := padicValRat.add_eq_of_lt (p := 5) hsum
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hF₀.ne'))
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
        (pow_ne_zero _ hVq)) (by rw [hval₁, hval₂]; omega)
    rw [← hmq, padicValRat.pow, hval₁] at hval
    norm_num only [Nat.cast_ofNat] at hval
    omega
  have hpow : (5 : ℤ) ^ padicValNat 5 p ≤ p := by
    have hd : (5 : ℕ) ^ padicValNat 5 p ∣ p := by
      simpa only [Nat.padicValNat_def] using pow_multiplicity_dvd (5 : ℕ) p
    have hb := Nat.le_of_dvd hp₀ hd
    exact_mod_cast hb
  have hpow₀ : (0 : ℤ) ≤ 5 ^ padicValNat 5 p := by positivity
  have hpow₂ : ((5 : ℤ) ^ padicValNat 5 p) ^ 2 ≤ (p : ℤ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (p : ℤ) - 5 ^ padicValNat 5 p by omega)
      (show 0 ≤ (p : ℤ) + 5 ^ padicValNat 5 p by positivity)]
  calc
    (5 : ℤ) ^ r ≤ 5 ^ (2 * padicValNat 5 p + 1) := pow_le_pow_right₀ (by norm_num) hr
    _ = 5 * (5 ^ padicValNat 5 p) ^ 2 := by rw [pow_succ, pow_mul']; ring
    _ ≤ 5 * (p : ℤ) ^ 2 := by nlinarith [hpow₂]

private theorem companion_fibonacci_small {p r k : ℕ} (hp : Odd p) (hp₃ : 3 ≤ p)
    (hp₇ : p ≤ 7) (hr : r < p) (hk : 0 < k)
    (h : lucasV fibonacciLucasParams p * (k : ℤ) ^ 2 +
      (lucasV fibonacciLucasParams p - 2) * k - 1 =
        (5 : ℤ) ^ r * lucasV fibonacciLucasParams p ^ 2) : False := by
  obtain ⟨n, hn⟩ := hp
  interval_cases p <;> try omega
  · interval_cases r <;> norm_num [lucasV, fibonacciLucasParams] at h
    · exact quadratic_ne_between (v := 4) (k := (k : ℤ)) (T := 1) (t := 1)
        (by norm_num) (by exact_mod_cast hk) (by norm_num) (by norm_num) (by norm_num) h
    · exact quadratic_ne_between (v := 4) (k := (k : ℤ)) (T := 5) (t := 4)
        (by norm_num) (by exact_mod_cast hk) (by norm_num) (by norm_num) (by norm_num) h
    · exact quadratic_ne_between (v := 4) (k := (k : ℤ)) (T := 25) (t := 9)
        (by norm_num) (by exact_mod_cast hk) (by norm_num) (by norm_num) (by norm_num) h
  · interval_cases r <;> norm_num [lucasV, fibonacciLucasParams] at h
    · exact quadratic_ne_between (v := 11) (k := (k : ℤ)) (T := 1) (t := 2)
        (by norm_num) (by exact_mod_cast hk) (by norm_num) (by norm_num) (by norm_num) h
    · exact quadratic_ne_between (v := 11) (k := (k : ℤ)) (T := 5) (t := 7)
        (by norm_num) (by exact_mod_cast hk) (by norm_num) (by norm_num) (by norm_num) h
    · exact quadratic_ne_between (v := 11) (k := (k : ℤ)) (T := 25) (t := 16)
        (by norm_num) (by exact_mod_cast hk) (by norm_num) (by norm_num) (by norm_num) h
    · exact quadratic_ne_between (v := 11) (k := (k : ℤ)) (T := 125) (t := 36)
        (by norm_num) (by exact_mod_cast hk) (by norm_num) (by norm_num) (by norm_num) h
    · exact quadratic_ne_between (v := 11) (k := (k : ℤ)) (T := 625) (t := 82)
        (by norm_num) (by exact_mod_cast hk) (by norm_num) (by norm_num) (by norm_num) h
  · interval_cases r <;> norm_num [lucasV, fibonacciLucasParams] at h
    · exact quadratic_ne_between (v := 29) (k := (k : ℤ)) (T := 1) (t := 4)
        (by norm_num) (by exact_mod_cast hk) (by norm_num) (by norm_num) (by norm_num) h
    · exact quadratic_ne_between (v := 29) (k := (k : ℤ)) (T := 5) (t := 11)
        (by norm_num) (by exact_mod_cast hk) (by norm_num) (by norm_num) (by norm_num) h
    · exact quadratic_ne_between (v := 29) (k := (k : ℤ)) (T := 25) (t := 26)
        (by norm_num) (by exact_mod_cast hk) (by norm_num) (by norm_num) (by norm_num) h
    · exact quadratic_ne_between (v := 29) (k := (k : ℤ)) (T := 125) (t := 59)
        (by norm_num) (by exact_mod_cast hk) (by norm_num) (by norm_num) (by norm_num) h
    · exact quadratic_ne_between (v := 29) (k := (k : ℤ)) (T := 625) (t := 134)
        (by norm_num) (by exact_mod_cast hk) (by norm_num) (by norm_num) (by norm_num) h
    · exact quadratic_ne_between (v := 29) (k := (k : ℤ)) (T := 3125) (t := 300)
        (by norm_num) (by exact_mod_cast hk) (by norm_num) (by norm_num) (by norm_num) h
    · exact quadratic_ne_between (v := 29) (k := (k : ℤ)) (T := 15625) (t := 672)
        (by norm_num) (by exact_mod_cast hk) (by norm_num) (by norm_num) (by norm_num) h

/-- **A quadratic equation in the companion Lucas sequence.** Let $x$ be a positive integer,
let $(V_n)$ be the companion Lucas sequence with parameters $(x, -1)$, given by $V_0 = 2$,
$V_1 = x$ and $V_{n+2} = x V_{n+1} + V_n$, and let $D = x^2 + 4$. Let $p, q, k$ be natural numbers
with $p$ odd and $q, k$ positive. If
$$
V_p k^2 + (V_p - 2) k - 1 = \pm D^{p-q} V_p^2
$$
in $\mathbb{Q}$, where the exponent $p - q$ may be negative, then $(p, q, k, x)$ is one of
$(1, 1, 1, 1)$, $(1, 1, 2, 1)$ and $(1, 1, 2, 5)$.

Source: Benjamin Earp-Lynch, Simon Earp-Lynch, Omar Kihel and Puntani Pongsumpun, *Extension of the
Equation ∑ j F_j^p = F_n^q to a Family of Lucas Sequences*, The Fibonacci Quarterly 62 (2024),
no. 3, Lemma 2.7 (`fq-2024-earplynch07182024-lem-2.7`). -/
public theorem lucasV_quadratic_eq_pm_discr_zpow (P : LucasSequenceParams)
    (hyP : P.q = -1) {p q k : ℕ} (hx : 0 < P.p) (hp : Odd p) (hq : 0 < q) (hk : 0 < k)
    (h : let V : ℚ := lucasV P p
      let D : ℚ := (P.p : ℚ) ^ 2 + 4
      V * k ^ 2 + (V - 2) * k - 1 = D ^ ((p : ℤ) - q) * V ^ 2 ∨
        V * k ^ 2 + (V - 2) * k - 1 = -(D ^ ((p : ℤ) - q) * V ^ 2)) :
    (p = 1 ∧ q = 1 ∧ k = 1 ∧ P.p = 1) ∨ (p = 1 ∧ q = 1 ∧ k = 2 ∧ P.p = 1) ∨
      (p = 1 ∧ q = 1 ∧ k = 2 ∧ P.p = 5) := by
  let V := lucasV P p
  let D := P.p ^ 2 + 4
  let a := V * (k : ℤ) ^ 2 + (V - 2) * k - 1
  have hrat : (a : ℚ) = ((P.p : ℚ) ^ 2 + 4) ^ ((p : ℤ) - q) *
      (lucasV P p : ℚ) ^ 2 ∨
      (a : ℚ) = -(((P.p : ℚ) ^ 2 + 4) ^ ((p : ℤ) - q) *
        (lucasV P p : ℚ) ^ 2) := by
    simpa only [a, V, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one] using h
  have hpq := nonnegative_exponent P hyP hx hp a hrat
  let r := p - q
  have he : (p : ℤ) - q = (r : ℤ) := by dsimp [r]; omega
  have hi : a = D ^ r * V ^ 2 ∨ a = -(D ^ r * V ^ 2) := by
    rw [he, zpow_natCast] at hrat
    dsimp [a, D, V]
    exact_mod_cast hrat
  by_cases hp₁ : p = 1
  · have hq₁ : q = 1 := by omega
    subst p
    subst q
    have hc := quadratic_unit_power hx (show 0 < (k : ℤ) by exact_mod_cast hk)
      (by simpa [a, D, V, r, lucasV] using hi)
    norm_cast at hc
    simpa using hc
  · have hp₃ : 3 ≤ p := by obtain ⟨n, hn⟩ := hp; omega
    have hV₄ : 4 ≤ V := by
      have hb := companion_three_le P hyP hx hp₃
      have hpol := mul_nonneg (show 0 ≤ P.p - 1 by omega) (sq_nonneg P.p)
      dsimp [V]
      nlinarith [hpol]
    have hD : 5 ≤ D := by dsimp [D]; nlinarith
    have hT : 0 ≤ D ^ r := pow_nonneg (by omega) _
    have hapos : 0 < a := by
      have hk₁ : (1 : ℤ) ≤ k := by exact_mod_cast hk
      have hk₂ : (1 : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
      dsimp [a]
      nlinarith [mul_nonneg (show 0 ≤ V - 2 by omega) (show 0 ≤ (k : ℤ) - 1 by omega),
        mul_nonneg (show 0 ≤ V by omega) (show 0 ≤ (k : ℤ) ^ 2 - 1 by omega)]
    have hpos : a = D ^ r * V ^ 2 := by
      rcases hi with hi | hi
      · exact hi
      · nlinarith [mul_nonneg hT (sq_nonneg V)]
    have hsize := quadratic_size_bound hV₄ (show 0 < (k : ℤ) by exact_mod_cast hk) hpos
    have hrp : r < p := by dsimp [r]; omega
    by_cases hx₁ : P.p = 1
    · have hP : P = fibonacciLucasParams := by cases P; simp_all [fibonacciLucasParams]
      subst P
      have hf : lucasV fibonacciLucasParams p * (k : ℤ) ^ 2 +
          (lucasV fibonacciLucasParams p - 2) * k - 1 =
            (5 : ℤ) ^ r * lucasV fibonacciLucasParams p ^ 2 := by
        exact hpos
      have hbound := companion_fibonacci_exponent hp (by omega) hf
      have hp₇ : p ≤ 7 := by
        by_contra hn
        have hg := companion_fibonacci_growth (p - 8)
        have he₈ : p - 8 + 8 = p := by omega
        rw [he₈] at hg
        change lucasV fibonacciLucasParams p * (lucasV fibonacciLucasParams p - 1) ^ 2 ≤
          128 * (5 : ℤ) ^ r at hsize
        nlinarith [hbound, hg]
      exact False.elim (companion_fibonacci_small hp hp₃ hp₇ hrp hk hf)
    · have hdiv : V ∣ 2 * (k : ℤ) + 1 := by
        use (k : ℤ) ^ 2 + k - D ^ r * V
        dsimp [a] at hpos
        nlinarith [hpos]
      have hx₂ : P.p ≠ 2 := by
        intro hx₂
        have hd := dvd_trans ((p_dvd_lucasU_two_mul_and_lucasV_of_odd P).2 p hp) hdiv
        rw [hx₂] at hd
        obtain ⟨t, ht⟩ := hd
        omega
      have hx₃ : 3 ≤ P.p := by omega
      have hg := companion_large_parameter P hyP hx₃ (p - 3)
      have he₃ : p - 3 + 3 = p := by omega
      have he₂ : p - 3 + 2 = p - 1 := by omega
      rw [he₃, he₂] at hg
      have hpow : D ^ r ≤ D ^ (p - 1) := pow_le_pow_right₀ (by omega) (by omega)
      change 128 * D ^ (p - 1) < V * (V - 1) ^ 2 at hg
      nlinarith [mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℤ) ≤ 128)]

end

end MetaMathlibExt
