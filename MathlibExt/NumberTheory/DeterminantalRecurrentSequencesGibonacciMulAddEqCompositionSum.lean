/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import MathlibExt.NumberTheory.GibonacciNumber
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.GibonacciCassini
import MathlibExt.NumberTheory.HoradamCompositionSumRecurrence

/-!
# Subsequences $G_{\ell n + m}$ of a Gibonacci sequence as composition sums

For non-negative integer seeds $y, z$, not both zero, `gibonacci_mul_add_eq_composition_sum`
writes $G_{\ell n + m}$ ($\ell \ge 1$, $n \ge 1$) as a weighted sum over the compositions of $n$.

The subsequence $g_k = G_{\ell k + m}$ satisfies $g_{k+2} = L_\ell g_{k+1} - (-1)^\ell g_k$. After
rescaling, it becomes a Horadam sequence whose parameters satisfy the hypotheses of
`horadam_eq_composition_sum`, which gives the composition sum. Both cases of the hypothesis on
$E^2$ say that $E^2 = (-1)^\ell (G_{\ell+m}^2 - L_\ell G_m G_{\ell+m} + (-1)^\ell G_m^2)$: by the
Cassini identities for Fibonacci and Gibonacci numbers, this value depends only on the parity of
$m$. For $m \ge \ell + 2$, the identity $L_\ell G_m - G_{\ell+m} = (-1)^\ell G_{m-\ell}$ with
$G_{m-\ell} > 0$ gives $B \ne 0$.

## References

* Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical Recurrent
  Sequences*, INTEGERS 25 (2025), Article A97, Theorem 3.
-/

namespace MetaMathlibExt

namespace gibonacci_mul_add_eq_composition_sum

-- Gibonacci numbers shifted by `k` in terms of Fibonacci numbers.
private lemma gibonacci_add_succ (y z : ℤ) (k j : ℕ) :
    gibonacciNumber y z (k + j + 1) =
      Nat.fib j * gibonacciNumber y z k + Nat.fib (j + 1) * gibonacciNumber y z (k + 1) := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one =>
    change gibonacciNumber y z (k + 1) + gibonacciNumber y z k = _
    rw [show 1 + 1 = 2 from rfl, Nat.fib_two]
    simp only [Nat.fib_one, Nat.cast_one, one_mul, add_comm]
  | more j ih₁ ih₂ =>
    have h : gibonacciNumber y z (k + (j + 2) + 1) =
        gibonacciNumber y z (k + (j + 1) + 1) + gibonacciNumber y z (k + j + 1) := by
      rw [show k + (j + 2) + 1 = k + j + 1 + 2 by omega,
        show k + (j + 1) + 1 = k + j + 1 + 1 by omega]
      rfl
    rw [h, ih₂, ih₁, Nat.fib_add_two (n := j + 1), Nat.fib_add_two (n := j)]
    push_cast
    ring

private lemma gibonacci_pos (y z : ℤ) (hy : 0 ≤ y) (hz : 0 ≤ z) (hyz : y ≠ 0 ∨ z ≠ 0)
    (k : ℕ) (hk : 2 ≤ k) : 0 < gibonacciNumber y z k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 0 + j + 1 := ⟨k - 1, by omega⟩
  rw [gibonacci_add_succ]
  have h₁ : (1 : ℤ) ≤ Nat.fib j := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have h₂ : (1 : ℤ) ≤ Nat.fib (j + 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  change 0 < (Nat.fib j : ℤ) * y + Nat.fib (j + 1) * z
  rcases hyz with h | h
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h)
    nlinarith
  · have hz' : 0 < z := lt_of_le_of_ne hz (Ne.symm h)
    nlinarith

private lemma fib_cassini (j : ℕ) :
    (-1 : ℂ) ^ (j + 1) = Nat.fib j * (Nat.fib j + Nat.fib (j + 1)) - (Nat.fib (j + 1) : ℂ) ^ 2 := by
  have h := lucasU_cassini fibonacciLucasParams j
  simp only [lucasU_fibonacciLucasParams] at h
  have h' : (Nat.fib (j + 1) : ℂ) ^ 2 - Nat.fib j * Nat.fib (j + 2) = (-1) ^ j := by
    exact_mod_cast h
  rw [Nat.fib_add_two, Nat.cast_add] at h'
  rw [pow_succ]
  linear_combination h'

-- The subsequence with step `j + 1` satisfies a second-order linear recurrence.
private lemma gibonacci_add_two_mul (y z : ℤ) (j k : ℕ) :
    (gibonacciNumber y z (k + 2 * (j + 1)) : ℂ) =
      lucasNumber (j + 1) * gibonacciNumber y z (k + (j + 1)) -
        (-1) ^ (j + 1) * gibonacciNumber y z k := by
  have h₁ := congrArg (Int.cast : ℤ → ℂ) (gibonacci_add_succ y z k j)
  have h₂ := congrArg (Int.cast : ℤ → ℂ) (gibonacci_add_succ y z (k + 1) j)
  have h₃ := congrArg (Int.cast : ℤ → ℂ) (gibonacci_add_succ y z (k + (j + 1)) j)
  have h₄ : (gibonacciNumber y z (k + 2) : ℂ) =
      gibonacciNumber y z (k + 1) + gibonacciNumber y z k := by
    exact_mod_cast rfl
  rw [show k + (j + 1) + j + 1 = k + 2 * (j + 1) by ring,
    show k + (j + 1) + 1 = k + 1 + j + 1 by ring] at h₃
  rw [show k + 1 + 1 = k + 2 by ring] at h₂
  rw [show k + j + 1 = k + (j + 1) by ring] at h₁
  push_cast at h₁ h₂ h₃
  rw [lucasNumber_add_one_eq_fib_add_fib, fib_cassini, Nat.fib_add_two]
  push_cast
  linear_combination h₃ + (Nat.fib (j + 1) : ℂ) * h₂ + (Nat.fib (j + 1) : ℂ) ^ 2 * h₄ -
    ((Nat.fib j : ℂ) + Nat.fib (j + 1)) * h₁

-- A rescaled solution of `g (k + 2) = r g (k + 1) + s g k` is a Horadam composition sum.
private lemma scaled_composition_sum (r s t b D A B : ℂ)
    (hD : D ^ 2 = t ^ 2 - r * t * b - s * b ^ 2) (hb : b ≠ 0) (hBdef : B = D - t)
    (hAdef : A = r * b + 2 * B) (hB : B ≠ 0) (hA : A ≠ 0) (g : ℕ → ℂ)
    (hg₀ : s * g 0 = -t) (hg₁ : g 1 = b) (hg : ∀ k, g (k + 2) = r * g (k + 1) + s * g k)
    (n : ℕ) (hn : 1 ≤ n) :
    g n = A ^ (n - 1) / (b ^ ((n : ℤ) - 2) * B ^ n) *
      ∑ c : Composition n, (-B ^ 2 / A) ^ (n - c.length) *
        ∏ i : Fin c.length, (D * (c.blocksFun i : ℂ) - t) := by
  set q := b * B / A with hq_def
  set x := -B ^ 2 / A with hx_def
  have hq : q ≠ 0 := div_ne_zero (mul_ne_zero hb hB) hA
  have hx : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hB)) hA
  let v : ℕ → ℂ := fun k => A / b ^ 2 * q ^ k * g k
  have hv₁ : v 1 = B := by
    simp only [v, hg₁, pow_one, q]
    field_simp
  have hv (k : ℕ) : v (k + 2) = r * q * v (k + 1) + s * q ^ 2 * v k := by
    simp only [v, hg k, pow_succ]
    ring
  have hRB : r * q - B = 2 * x := by
    simp only [q, x]
    field_simp
    rw [hAdef]
    ring
  have hkey : B ^ 2 + t * A + s * b ^ 2 = 0 := by
    rw [hAdef, hBdef]
    linear_combination hD
  have hxx : x ^ 2 - t * x + s * q ^ 2 = 0 := by
    have h : x ^ 2 - t * x + s * q ^ 2 = B ^ 2 / A ^ 2 * (B ^ 2 + t * A + s * b ^ 2) := by
      simp only [q, x]
      field_simp
      ring
    rw [h, hkey, mul_zero]
  have hSP : v 0 * (s * q ^ 2) = t * x := by
    have h : v 0 * (s * q ^ 2) = s * g 0 * (A / b ^ 2 * q ^ 2) := by
      simp only [v]
      ring
    rw [h, hg₀]
    simp only [q, x]
    field_simp
  have hQR : B - r * q = -(2 * x) := by linear_combination -hRB
  have hcond : (B - r * q) ^ 2 = 4 * (s * q ^ 2) * (v 0 - 1) := by
    rw [hQR]
    linear_combination 4 * hxx - 4 * hSP
  have hcond₀ : 4 * (s * q ^ 2) * (v 0 - 1) ≠ 0 := by
    rw [← hcond, hQR]
    exact pow_ne_zero 2 (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hx))
  have hd : (r * q - B) / 2 = x := by
    rw [hRB]
    ring
  have he : 2 * v 0 * (s * q ^ 2) / (r * q - B) = t := by
    rw [hRB, mul_assoc, hSP]
    field_simp
  have hBt : B + t = D := by
    rw [hBdef]
    ring
  have hsum := horadam_eq_composition_sum (v 0) B (r * q) (s * q ^ 2) hcond hcond₀ v rfl hv₁ hv
    n hn
  rw [hd, he, hBt] at hsum
  have hfac : A ^ (n - 1) / (b ^ ((n : ℤ) - 2) * B ^ n) * (A / b ^ 2 * q ^ n) = 1 := by
    rw [zpow_sub₀ hb, zpow_natCast, zpow_ofNat, hq_def, div_pow, mul_pow]
    conv in A ^ n => rw [show A ^ n = A ^ (n - 1) * A by
      rw [← pow_succ, Nat.sub_add_cancel hn]]
    field_simp
  rw [← hsum]
  calc g n = (A ^ (n - 1) / (b ^ ((n : ℤ) - 2) * B ^ n) * (A / b ^ 2 * q ^ n)) * g n := by
        rw [hfac, one_mul]
    _ = A ^ (n - 1) / (b ^ ((n : ℤ) - 2) * B ^ n) * v n := by
        simp only [v]
        ring

end gibonacci_mul_add_eq_composition_sum

open gibonacci_mul_add_eq_composition_sum in
/-- **Subsequences $G_{\ell n + m}$ of a Gibonacci sequence as composition sums.** Let $y$ and $z$
be non-negative integers, not both zero, let $(G_k)$ be the Gibonacci sequence with $G_0 = y$
and $G_1 = z$, and let $L_k$ be the Lucas numbers. Let $\ell \ge 1$, $m \ge 0$ and $n \ge 1$, and
let $E$ be a complex number with $E^2 = (-1)^\ell G_\ell (G_\ell - L_\ell y) + y^2$ if $m$ is
even and $E^2 = (-1)^\ell G_{\ell+1} (G_{\ell+1} - L_\ell z) + z^2$ if $m$ is odd. Write
$A = L_\ell G_{\ell+m} - 2(-1)^\ell G_m + 2E$ and $B = (-1)^{\ell+1} G_m + E$, and assume that
$m \ge \ell + 2$ or $G_{\ell+m} B \ne 0$. Then
$$G_{\ell n + m} = \frac{A^{n-1}}{G_{\ell+m}^{n-2} B^n} \sum_c \left(-\frac{B^2}{A}\right)^{n-r}
\prod_{i=1}^{r} (E c_i - (-1)^\ell G_m),$$
where the sum runs over all compositions $c = (c_1, \dots, c_r)$ of $n$ (tuples of positive
integers with $c_1 + \dots + c_r = n$) and $r$ is the number of parts of $c$.

This is identity (35) of the source; for $0 \le m \le \ell + 1$ the condition $G_{\ell+m} B \ne 0$
is the source's sufficient condition.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Theorem 3 (`integers-2025-A97-thm-3`). -/
public theorem gibonacci_mul_add_eq_composition_sum (y z : ℤ) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyz : y ≠ 0 ∨ z ≠ 0) (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (E : ℂ)
    (hE : E ^ 2 = if Even m then
        (-1) ^ ℓ * (gibonacciNumber y z ℓ : ℂ) *
          ((gibonacciNumber y z ℓ : ℂ) - lucasNumber ℓ * y) + (y : ℂ) ^ 2
      else
        (-1) ^ ℓ * (gibonacciNumber y z (ℓ + 1) : ℂ) *
          ((gibonacciNumber y z (ℓ + 1) : ℂ) - lucasNumber ℓ * z) + (z : ℂ) ^ 2)
    (hm : ℓ + 2 ≤ m ∨
      (gibonacciNumber y z (ℓ + m) : ℂ) * ((-1) ^ (ℓ + 1) * gibonacciNumber y z m + E) ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) :
    (gibonacciNumber y z (ℓ * n + m) : ℂ) =
      ((lucasNumber ℓ : ℂ) * gibonacciNumber y z (ℓ + m) -
          2 * (-1) ^ ℓ * gibonacciNumber y z m + 2 * E) ^ (n - 1) /
        ((gibonacciNumber y z (ℓ + m) : ℂ) ^ ((n : ℤ) - 2) *
          ((-1) ^ (ℓ + 1) * (gibonacciNumber y z m : ℂ) + E) ^ n) *
      ∑ c : Composition n,
        (-((-1) ^ (ℓ + 1) * (gibonacciNumber y z m : ℂ) + E) ^ 2 /
          ((lucasNumber ℓ : ℂ) * gibonacciNumber y z (ℓ + m) -
            2 * (-1) ^ ℓ * gibonacciNumber y z m + 2 * E)) ^ (n - c.length) *
        ∏ i : Fin c.length,
          (E * (c.blocksFun i : ℂ) - (-1) ^ ℓ * gibonacciNumber y z m) := by
  obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 1 := ⟨ℓ - 1, by omega⟩
  let σ : ℂ := (-1) ^ (j + 1)
  let L : ℂ := lucasNumber (j + 1)
  let f : ℂ := Nat.fib j
  let f' : ℂ := Nat.fib (j + 1)
  let C : ℂ := (z : ℂ) ^ 2 - y * z - y ^ 2
  have hσ : σ = f * (f + f') - f' ^ 2 := fib_cassini j
  have hσ₂ : σ ^ 2 = 1 := by
    change ((-1 : ℂ) ^ (j + 1)) ^ 2 = 1
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hL : L = f + (f + f') := by
    simp only [L, f, f', lucasNumber_add_one_eq_fib_add_fib, Nat.fib_add_two]
    push_cast
    ring
  have hf' : f' ≠ 0 := by
    simp only [f', ne_eq, Nat.cast_eq_zero]
    exact (Nat.fib_pos.mpr (Nat.succ_pos j)).ne'
  -- The quadratic form behind the hypothesis on `E ^ 2`.
  have hW (k : ℕ) : σ ^ 2 * (gibonacciNumber y z k : ℂ) ^ 2 -
      σ * L * gibonacciNumber y z k * gibonacciNumber y z (j + 1 + k) +
      σ * (gibonacciNumber y z (j + 1 + k) : ℂ) ^ 2 = σ * f' ^ 2 * ((-1) ^ k * C) := by
    have hshift := congrArg (Int.cast : ℤ → ℂ) (gibonacci_add_succ y z k j)
    rw [show k + j + 1 = j + 1 + k by ring] at hshift
    push_cast at hshift
    have hcas := congrArg (Int.cast : ℤ → ℂ) (gibonacci_cassini_of_pos y z (k + 1) (by omega))
    rw [Nat.add_sub_cancel] at hcas
    push_cast at hcas
    have hrec : (gibonacciNumber y z (k + 1 + 1) : ℂ) =
        gibonacciNumber y z (k + 1) + gibonacciNumber y z k := by
      exact_mod_cast rfl
    rw [hrec] at hcas
    rw [hshift, hL]
    linear_combination (σ * (gibonacciNumber y z k : ℂ) ^ 2) * hσ - (σ * f' ^ 2) * hcas
  have hD : E ^ 2 = ((-1) ^ (j + 1) * (gibonacciNumber y z m : ℂ)) ^ 2 -
      L * ((-1) ^ (j + 1) * gibonacciNumber y z m) * gibonacciNumber y z (j + 1 + m) -
      (-1) ^ (j + 1 + 1) * (gibonacciNumber y z (j + 1 + m) : ℂ) ^ 2 := by
    have hWm := hW m
    split_ifs at hE with hpar
    · have hW0 := hW 0
      rw [hpar.neg_one_pow] at hWm
      rw [add_zero, pow_zero, show gibonacciNumber y z 0 = y from rfl] at hW0
      linear_combination hE + hW0 - hWm - (y : ℂ) ^ 2 * hσ₂
    · have hW1 := hW 1
      rw [(Nat.not_even_iff_odd.mp hpar).neg_one_pow] at hWm
      rw [pow_one, show gibonacciNumber y z 1 = z from rfl] at hW1
      linear_combination hE + hW1 - hWm - (z : ℂ) ^ 2 * hσ₂
  have hbB : (gibonacciNumber y z (j + 1 + m) : ℂ) ≠ 0 ∧
      (-1) ^ (j + 1 + 1) * (gibonacciNumber y z m : ℂ) + E ≠ 0 := by
    rcases hm with hm | hm
    · have hb : (gibonacciNumber y z (j + 1 + m) : ℂ) ≠ 0 := by
        exact_mod_cast (gibonacci_pos y z hy hz hyz _ (by omega)).ne'
      refine ⟨hb, fun hB0 => ?_⟩
      have hp : (gibonacciNumber y z (m - (j + 1)) : ℂ) ≠ 0 := by
        exact_mod_cast (gibonacci_pos y z hy hz hyz _ (by omega)).ne'
      have h := gibonacci_add_two_mul y z j (m - (j + 1))
      rw [show m - (j + 1) + 2 * (j + 1) = j + 1 + m by omega,
        show m - (j + 1) + (j + 1) = m by omega] at h
      exact mul_ne_zero hb hp (by
        linear_combination σ * (gibonacciNumber y z (j + 1 + m) : ℂ) * h -
          (E + σ * gibonacciNumber y z m) * hB0 + hD -
          (gibonacciNumber y z (j + 1 + m) : ℂ) * gibonacciNumber y z (m - (j + 1)) * hσ₂)
    · exact ⟨left_ne_zero_of_mul hm, right_ne_zero_of_mul hm⟩
  have hA : L * gibonacciNumber y z (j + 1 + m) - 2 * (-1) ^ (j + 1) * gibonacciNumber y z m +
      2 * E ≠ 0 := by
    intro hA0
    refine mul_ne_zero (pow_ne_zero 2 hbB.1)
      (mul_ne_zero (by norm_num : (5 : ℂ) ≠ 0) (pow_ne_zero 2 hf')) ?_
    linear_combination 4 * hD -
      (2 * E + 2 * σ * gibonacciNumber y z m - L * gibonacciNumber y z (j + 1 + m)) * hA0 -
      (gibonacciNumber y z (j + 1 + m) : ℂ) ^ 2 * (L + 2 * f + f') * hL +
      4 * (gibonacciNumber y z (j + 1 + m) : ℂ) ^ 2 * hσ
  let g (k : ℕ) : ℂ := gibonacciNumber y z ((j + 1) * k + m)
  have hg₀ : (-1) ^ (j + 1 + 1) * g 0 = -((-1) ^ (j + 1) * gibonacciNumber y z m) := by
    simp only [g, mul_zero, zero_add]
    ring
  have hg₁ : g 1 = gibonacciNumber y z (j + 1 + m) := by
    simp only [g, mul_one]
  have hg (k : ℕ) : g (k + 2) = L * g (k + 1) + (-1) ^ (j + 1 + 1) * g k := by
    have h := gibonacci_add_two_mul y z j ((j + 1) * k + m)
    rw [show (j + 1) * k + m + 2 * (j + 1) = (j + 1) * (k + 2) + m by ring,
      show (j + 1) * k + m + (j + 1) = (j + 1) * (k + 1) + m by ring] at h
    simp only [g, h, L]
    ring
  exact scaled_composition_sum L ((-1) ^ (j + 1 + 1)) ((-1) ^ (j + 1) * gibonacciNumber y z m)
    (gibonacciNumber y z (j + 1 + m)) E
    (L * gibonacciNumber y z (j + 1 + m) - 2 * (-1) ^ (j + 1) * gibonacciNumber y z m + 2 * E)
    ((-1) ^ (j + 1 + 1) * gibonacciNumber y z m + E) hD hbB.1 (by ring) (by ring) hbB.2 hA
    g hg₀ hg₁ hg n hn

end MetaMathlibExt
