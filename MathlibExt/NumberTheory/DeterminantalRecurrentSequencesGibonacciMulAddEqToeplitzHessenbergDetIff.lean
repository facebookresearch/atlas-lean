/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import MathlibExt.NumberTheory.GibonacciNumber
import Mathlib.Tactic.NormNum.IsSquare
import MathlibExt.NumberTheory.GibonacciCassini
import Mathlib.RingTheory.PowerSeries.Inverse
import MathlibExt.NumberTheory.GibonacciCompositionSum
import MathlibExt.NumberTheory.HoradamCompositionSumRecurrence

/-!
# Multiples of shifted Gibonacci sequences as Toeplitz–Hessenberg determinants

For nonnegative integer seeds not both zero, shift `m ≥ 3`, and nonzero complex
multiplier `k`, this module characterizes the affine-geometric determinant representations
of `k G_{n+m}` for every `n ≥ 1`. The determinant generating function gives a quadratic
condition on the first shifted values, and the Gibonacci Cassini identity expresses its
roots in terms of the initial seeds.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Theorem 2
(`integers-2025-A97-thm-2`).
-/

namespace MetaMathlibExt

open PowerSeries

private lemma seed_invariant_ne_zero (y z : ℤ) (hyz : y ≠ 0 ∨ z ≠ 0) :
    y ^ 2 + y * z - z ^ 2 ≠ 0 := by
  intro h
  by_cases hy : y = 0
  · subst y
    have hz : z = 0 := by nlinarith
    exact hyz.elim (fun h => h rfl) (fun h => h hz)
  have hq : (y : ℚ) ^ 2 + (y : ℚ) * z - (z : ℚ) ^ 2 = 0 := by
    exact_mod_cast h
  have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have hs : IsSquare (5 : ℚ) := by
    refine ⟨(2 * z - y : ℚ) / y, ?_⟩
    field_simp
    linear_combination 4 * hq
  norm_num at hs

private lemma determinant_condition (f : ℕ → ℂ)
    (hf : ∀ n, f (n + 2) = f (n + 1) + f n)
    (hankel : f 2 ^ 2 - f 1 * f 3 ≠ 0) (hne : f 0 ≠ f 1) :
    (∃ a b c d : ℂ, ∀ n : ℕ, 1 ≤ n →
      f n = Matrix.det (fun i j : Fin n =>
        if (j : ℕ) ≤ (i : ℕ) + 1 then
          (if (i : ℕ) + 1 - (j : ℕ) = 0 then a
            else (b * (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℂ) + c) * d ^ ((i : ℕ) + 1 - (j : ℕ)))
        else 0)) ↔ (f 1 - 1) ^ 2 = 4 * (f 0 - 1) := by
  let F := mk (fun n => if n = 0 then 0 else f n)
  constructor
  · rintro ⟨a, b, c, d, hu⟩
    have h := toeplitzHessenberg_det_linear_mul_pow_generatingFunction a b c d
    have he : mk (fun n => if n = 0 then 0 else
        Matrix.det (fun i j : Fin n =>
          if (j : ℕ) ≤ (i : ℕ) + 1 then
            (if (i : ℕ) + 1 - (j : ℕ) = 0 then a
              else (b * (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℂ) + c) * d ^ ((i : ℕ) + 1 - (j : ℕ)))
          else 0)) = F := by
      ext n
      by_cases hn : n = 0
      · simp [F, hn]
      · simp only [F, coeff_mk, hn, ite_false, hu n (by omega)]
    rw [he] at h
    have hn : C d * X * (C (b + c) + C (a * c * d) * X) =
        C (d * (b + c)) * X + C (a * c * d ^ 2) * X ^ 2 := by
      simp only [map_mul, map_pow]
      ring
    rw [hn, mul_add, mul_add, mul_one, ← mul_assoc, ← mul_assoc] at h
    have h1 := congrArg (coeff 1) h
    have h2 := congrArg (coeff 2) h
    have h3 := congrArg (coeff 3) h
    have h4 := congrArg (coeff 4) h
    simp only [F, map_add, coeff_mk, coeff_succ_mul_X, coeff_mul_C,
      coeff_mul_X_pow', coeff_C, ite_true, ite_false, one_ne_zero, Nat.reduceEqDiff,
      zero_mul, zero_add, add_zero, Nat.reduceSub, Nat.reduceLeDiff] at h1 h2 h3 h4
    let P := d * (2 * a - b - c)
    let Q := a * d ^ 2 * (a - c)
    have he1 : (P + 1) * f 2 + (Q + 1) * f 1 = 0 := by
      linear_combination h3 - hf 1
    have he2 : (P + 1) * f 3 + (Q + 1) * f 2 = 0 := by
      linear_combination h4 - hf 2
    have hP : P = -1 := by
      have hmul : (P + 1) * (f 2 ^ 2 - f 1 * f 3) = 0 := by
        linear_combination f 2 * he1 - f 1 * he2
      have hz := (mul_eq_zero.mp hmul).resolve_right hankel
      linear_combination hz
    have hQ : Q = -1 := by
      have hmul : (Q + 1) * (f 2 ^ 2 - f 1 * f 3) = 0 := by
        linear_combination f 2 * he2 - f 3 * he1
      have hz := (mul_eq_zero.mp hmul).resolve_right hankel
      linear_combination hz
    have ha : 2 * a * d = f 1 - 1 := by
      dsimp only [P] at hP
      linear_combination hP - h1
    have hac : a * c * d ^ 2 = f 0 := by
      linear_combination -h2 + hf 0 + f 1 * hP
    have hsq : (a * d) ^ 2 = f 0 - 1 := by
      dsimp only [Q] at hQ
      linear_combination hQ + hac
    calc
      (f 1 - 1) ^ 2 = (2 * a * d) ^ 2 := by rw [ha]
      _ = 4 * (f 0 - 1) := by linear_combination 4 * hsq
  · intro hsq
    let a := (f 1 - 1) / 2
    have ha : a ≠ 0 := by
      intro ha
      have h1 : f 1 = 1 := by dsimp only [a] at ha; linear_combination 2 * ha
      have h0 : f 0 = 1 := by rw [h1] at hsq; linear_combination -(1 / 4 : ℂ) * hsq
      exact hne (h0.trans h1.symm)
    let c := f 0 / a
    let b := f 1 - c
    have hbc : b + c = f 1 := by dsimp only [b]; ring
    have hP : 2 * a - b - c = -1 := by dsimp only [a, b]; ring
    have hac : a * c = f 0 := by dsimp only [c]; field_simp [ha]
    have hQ : a * (a - c) = -1 := by
      have hs : a ^ 2 = f 0 - 1 := by
        dsimp only [a]
        linear_combination (1 / 4 : ℂ) * hsq
      linear_combination hs - hac
    have h := toeplitzHessenberg_det_linear_mul_pow_generatingFunction a b c 1
    simp only [one_mul, one_pow, mul_one, hP, hbc, hQ, hac, map_neg, map_one] at h
    have hF : F * (1 - X - X ^ 2) = C (f 1) * X + C (f 0) * X ^ 2 := by
      rw [mul_sub, mul_sub, mul_one]
      ext n
      rcases n with _ | _ | _ | n
      · simp [F]
      · simp [F, coeff_mul_X_pow', coeff_C]
      · have ht : f 2 - f 1 = f 0 := by linear_combination hf 0
        simpa [F, coeff_mul_X_pow', coeff_C] using ht
      · have ht : f (n + 3) - f (n + 2) - f (n + 1) = 0 := by
          linear_combination hf (n + 1)
        simpa [F, coeff_mul_X_pow', coeff_C] using ht
    have hden : IsUnit (1 - X - X ^ 2 : PowerSeries ℂ) := by
      apply isUnit_iff_constantCoeff.mpr
      simp
    have he : mk (fun n => if n = 0 then 0 else
        Matrix.det (fun i j : Fin n =>
          if (j : ℕ) ≤ (i : ℕ) + 1 then
            (if (i : ℕ) + 1 - (j : ℕ) = 0 then a
              else (b * (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℂ) + c) * 1 ^ ((i : ℕ) + 1 - (j : ℕ)))
          else 0)) = F := by
      apply hden.mul_right_cancel
      calc
        _ = C (f 1) * X + C (f 0) * X ^ 2 := by
          simp only [one_pow, mul_one]
          convert h using 1 <;> ring
        _ = _ := hF.symm
    refine ⟨a, b, c, 1, fun n hn => ?_⟩
    have hec := congrArg (coeff n) he
    simpa only [F, coeff_mk, ite_eq_right (by omega : n ≠ 0)] using hec.symm

@[expose] public section

/-- **Multiples of a shifted Gibonacci sequence that are Toeplitz–Hessenberg determinants.** Let
$y$ and $z$ be non-negative integers, not both zero, and let $(G_k)$ be the Gibonacci sequence
with $G_0 = y$ and $G_1 = z$. For complex numbers $a, b, c, d$ and $n \ge 1$, let
$u_n(a, b, c, d)$ be the determinant of the $n \times n$ matrix whose entry in row $i$ and column
$j$ is $a$ if $j = i + 1$, is $(bp + c) d^p$ with $p = i - j + 1$ if $j \le i$, and is $0$ if
$j > i + 1$. Let $m \ge 3$ and let $k$ be a nonzero complex number. There are complex numbers
$a, b, c, d$ with $k G_{n+m} = u_n(a, b, c, d)$ for every $n \ge 1$ if and only if there is a
complex number $D$ with $D^2 = (-1)^m (y^2 + yz - z^2)$ and
$k = (G_{m+2} + G_m + 2D) / G_{m+1}^2$.

This is the uniqueness part of Theorem 2 of the source. The case $k = 0$ is excluded: there any
$a, b, c$ with $d = 0$ work trivially, since $u_n(a, b, c, 0) = 0$.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Theorem 2 (`integers-2025-A97-thm-2`). -/
public theorem gibonacci_mul_add_eq_toeplitzHessenberg_det_iff (y z : ℤ) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hyz : y ≠ 0 ∨ z ≠ 0) (m : ℕ) (hm : 3 ≤ m) (k : ℂ) (hk : k ≠ 0) :
    (∃ a b c d : ℂ, ∀ n : ℕ, 1 ≤ n →
      k * (gibonacciNumber y z (n + m) : ℂ) =
        Matrix.det (fun i j : Fin n =>
          if (j : ℕ) ≤ (i : ℕ) + 1 then
            (if (i : ℕ) + 1 - (j : ℕ) = 0 then a
              else (b * (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℂ) + c) * d ^ ((i : ℕ) + 1 - (j : ℕ)))
          else 0)) ↔
      ∃ D : ℂ, D ^ 2 = (-1) ^ m * ((y : ℂ) ^ 2 + y * z - z ^ 2) ∧
        k = ((gibonacciNumber y z (m + 2) : ℂ) + gibonacciNumber y z m + 2 * D) /
          (gibonacciNumber y z (m + 1) : ℂ) ^ 2 := by
  let A : ℂ := gibonacciNumber y z m
  let B : ℂ := gibonacciNumber y z (m + 1)
  let E : ℂ := A ^ 2 + A * B - B ^ 2
  have hnext : (gibonacciNumber y z (m + 2) : ℂ) = B + A := by
    dsimp only [A, B]
    exact_mod_cast (show gibonacciNumber y z (m + 2) =
      gibonacciNumber y z (m + 1) + gibonacciNumber y z m from rfl)
  have hE : E = (-1) ^ m * ((y : ℂ) ^ 2 + y * z - z ^ 2) := by
    have hc := gibonacci_cassini_of_pos y z (m + 1) (by omega)
    rw [Nat.add_sub_cancel] at hc
    have hcc : (gibonacciNumber y z (m + 2) : ℂ) * A - B ^ 2 =
        (-1 : ℂ) ^ (m + 1) * ((z : ℂ) ^ 2 - y * z - y ^ 2) := by
      dsimp only [A, B]
      exact_mod_cast hc
    rw [hnext, pow_succ] at hcc
    dsimp only [E]
    linear_combination hcc
  have hE0 : E ≠ 0 := by
    rw [hE]
    apply mul_ne_zero (pow_ne_zero _ (by norm_num))
    exact_mod_cast seed_invariant_ne_zero y z hyz
  have hBA : B * (A - B) ≠ 0 := by
    intro h
    have hroot : (-A) ^ 2 = (-1) ^ m * ((y : ℂ) ^ 2 + y * z - z ^ 2) := by
      rw [← hE]
      dsimp only [E]
      linear_combination -h
    have hzero : (gibonacciNumber y z m : ℂ) + -A = 0 := by dsimp only [A]; ring
    have hfirst := gibonacci_add_eq_composition_sum y z hy hz hyz m hm (-A) hroot 1
      (by omega)
    have hsecond := gibonacci_add_eq_composition_sum y z hy hz hyz m hm (-A) hroot 2
      (by omega)
    have hB : B = 0 := by
      simpa [hzero, add_comm 1 m, B] using hfirst
    have hC : (gibonacciNumber y z (m + 2) : ℂ) = 0 := by
      simpa [hzero, add_comm 2 m] using hsecond
    have hA : A = 0 := by linear_combination hC - hnext - hB
    exact hE0 (by simp [E, hA, hB])
  have hB : B ≠ 0 := (mul_ne_zero_iff.mp hBA).1
  have hAB : A ≠ B := sub_ne_zero.mp (mul_ne_zero_iff.mp hBA).2
  let f (n : ℕ) : ℂ := k * (gibonacciNumber y z (n + m) : ℂ)
  have hf (n : ℕ) : f (n + 2) = f (n + 1) + f n := by
    have hr : (gibonacciNumber y z ((n + m) + 2) : ℂ) =
        gibonacciNumber y z ((n + m) + 1) + gibonacciNumber y z (n + m) := by
      exact_mod_cast (show gibonacciNumber y z ((n + m) + 2) =
        gibonacciNumber y z ((n + m) + 1) + gibonacciNumber y z (n + m) from rfl)
    dsimp only [f]
    rw [add_right_comm n 2 m, hr, add_right_comm n 1 m, mul_add]
  have hf0 : f 0 = k * A := by simp only [f, zero_add, A]
  have hf1 : f 1 = k * B := by simp only [f, add_comm 1 m, B]
  have hh : f 2 ^ 2 - f 1 * f 3 = k ^ 2 * E := by
    rw [hf 1, hf 0, hf0, hf1]
    dsimp only [E]
    ring
  have hh0 : f 2 ^ 2 - f 1 * f 3 ≠ 0 := by
    rw [hh]
    exact mul_ne_zero (pow_ne_zero _ hk) hE0
  have hne : f 0 ≠ f 1 := by
    rw [hf0, hf1]
    exact fun h => hAB (mul_left_cancel₀ hk h)
  change (∃ a b c d : ℂ, ∀ n : ℕ, 1 ≤ n → f n = _) ↔ _
  rw [determinant_condition f hf hh0 hne, hf0, hf1]
  constructor
  · intro hq
    let D := (k * B ^ 2 - 2 * A - B) / 2
    have hD : D ^ 2 = E := by
      dsimp only [D, E]
      linear_combination (B ^ 2 / 4) * hq
    refine ⟨D, hD.trans hE, ?_⟩
    rw [hnext]
    change k = (B + A + A + 2 * D) / B ^ 2
    apply (eq_div_iff (pow_ne_zero _ hB)).mpr
    dsimp only [D]
    ring
  · rintro ⟨D, hD, hkD⟩
    have hDE : D ^ 2 = E := hD.trans hE.symm
    rw [hnext] at hkD
    have he : k * B ^ 2 = 2 * A + B + 2 * D := by
      have ht := (eq_div_iff (pow_ne_zero 2 hB)).mp hkD
      linear_combination ht
    have hmul : B ^ 2 * ((k * B - 1) ^ 2 - 4 * (k * A - 1)) = 0 := by
      dsimp only [E] at hDE
      linear_combination (k * B ^ 2 - 2 * A - B + 2 * D) * he + 4 * hDE
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hB))

end

end MetaMathlibExt
