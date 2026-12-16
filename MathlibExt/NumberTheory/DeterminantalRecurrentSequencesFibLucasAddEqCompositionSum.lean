/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import MathlibExt.NumberTheory.LucasSequence
import MathlibExt.NumberTheory.GibonacciCassini
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.GibonacciCompositionSum
import MathlibExt.NumberTheory.HoradamCompositionSumRecurrence

/-!
# Fibonacci and Lucas translates as composition sums

For shifts `m ≥ 3`, `fib_lucas_add_eq_composition_sum` specializes
`gibonacci_add_eq_composition_sum` at Fibonacci and Lucas-number seeds. For shifts
`m = 0, 1, 2`, the same identity is proved from the Horadam composition-sum identity
(`horadam_eq_composition_sum`), since the general Gibonacci version requires
`m ≥ 3`; the case `m = 1` of the Fibonacci part uses the hypothesis `λ = 1`.

## References

- Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical Recurrent
  Sequences*, INTEGERS 25 (2025), Article A97, Corollary 5 (`integers-2025-A97-cor-5`).
- Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical Recurrent
  Sequences*, INTEGERS 25 (2025), Article A97, Theorem 2 (`integers-2025-A97-thm-2`).
- Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical Recurrent
  Sequences*, INTEGERS 25 (2025), Article A97, Theorem 1 (`integers-2025-A97-thm-1`).
-/

namespace MetaMathlibExt

@[expose] public section

namespace fib_lucas_add_eq_composition_sum

-- Composition sums in the translated-Gibonacci normal form.
private noncomputable def compSum (D a x : ℂ) (n : ℕ) : ℂ :=
  ∑ c : Composition n, x ^ (n - c.length) * ∏ i : Fin c.length, (D * (c.blocksFun i : ℂ) + a)

-- Match the first two coefficients and the Horadam recurrence of the rescaled sequence.
-- This proves the same rescaling as the private `scaledSum` in
-- `MathlibExt.NumberTheory.GibonacciCompositionSum`, which cannot be imported.
private lemma scaledCompSum (r s a b D : ℂ) (hD : D ^ 2 = a ^ 2 + r * a * b - s * b ^ 2)
    (hs : s ≠ 0) (hb : b ≠ 0) (hB : a + D ≠ 0) (hA : r * b + 2 * (a + D) ≠ 0)
    (g : ℕ → ℂ) (hg₁ : g 1 = b) (hg₂ : g 2 = r * b + a)
    (hg : ∀ k, g (k + 2) = r * g (k + 1) + s * g k) (n : ℕ) (hn : 1 ≤ n) :
    let B := a + D
    let A := r * b + 2 * B
    compSum D a (-B ^ 2 / A) n = A / b ^ 2 * (b * B / A) ^ n * g n := by
  let B := a + D
  let A := r * b + 2 * B
  let x := -B ^ 2 / A
  let q := b * B / A
  change compSum D a x n = A / b ^ 2 * q ^ n * g n
  change A ≠ 0 at hA
  change B ≠ 0 at hB
  have hr : 2 * x + B = r * q := by
    dsimp only [x, q]
    field_simp [hA]
    dsimp only [A]
    ring
  have hs' : x ^ 2 + a * x = -(s * q ^ 2) := by
    dsimp only [x, q]
    field_simp [hA]
    dsimp only [A, B]
    linear_combination hD
  let R := r * q
  let S := s * q ^ 2
  let p := -(a * x) / S
  have hx : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hB)) hA
  have hS : S ≠ 0 := mul_ne_zero hs (pow_ne_zero _ (div_ne_zero (mul_ne_zero hb hB) hA))
  have hp : p * S = -(a * x) := div_mul_cancel₀ _ hS
  have hRB : R - B = 2 * x := by
    change r * q - B = 2 * x
    linear_combination -hr
  have hdisc : 4 * S * (p - 1) = 4 * x ^ 2 := by
    change x ^ 2 + a * x = -S at hs'
    linear_combination 4 * hp - 4 * hs'
  have he : 2 * p * S / (R - B) = -a := by
    rw [mul_assoc, hp, hRB]
    field_simp [hx]
  let v : ℕ → ℂ := fun k => if k = 0 then p else A / b ^ 2 * q ^ k * g k
  have hv0 : v 0 = p := by
    dsimp only [v]
    simp
  have hv1 : v 1 = B := by
    have h1 : v 1 = A / b ^ 2 * q ^ 1 * g 1 := by
      dsimp only [v]
      simp
    rw [h1, hg₁, pow_one]
    dsimp only [q]
    field_simp [hA, hb]
  have hv2 : v 2 = R * B + S * p := by
    have h2 : v 2 = A / b ^ 2 * q ^ 2 * g 2 := by
      dsimp only [v]
      simp
    rw [h2, hg₂, mul_comm S p, hp]
    dsimp only [R, q, x]
    rw [div_pow, mul_pow]
    field_simp [hA, hb]
  have hv : ∀ k, v (k + 2) = R * v (k + 1) + S * v k := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have e2 : (0 : ℕ) + 2 = 2 := rfl
      have e1 : (0 : ℕ) + 1 = 1 := rfl
      rw [e2, e1, hv1, hv0]
      exact hv2
    · have h1 : v (k + 2) = A / b ^ 2 * q ^ (k + 2) * g (k + 2) := by
        dsimp only [v]
        simp
      have h2 : v (k + 1) = A / b ^ 2 * q ^ (k + 1) * g (k + 1) := by
        dsimp only [v]
        simp
      have h3 : v k = A / b ^ 2 * q ^ k * g k := by
        dsimp only [v]
        simp [hk]
      rw [h1, h2, h3, hg k]
      simp only [R, S, pow_succ]
      ring
  have hH : (B - R) ^ 2 = 4 * S * (p - 1) := by
    rw [show B - R = - (R - B) by ring, hRB, hdisc]
    ring
  have hH0 : 4 * S * (p - 1) ≠ 0 := by
    rw [hdisc]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx)
  have heq := horadam_eq_composition_sum p B R S hH hH0 v hv0 hv1 hv n hn
  have hn0 : n ≠ 0 := by omega
  have hvn : v n = A / b ^ 2 * q ^ n * g n := by
    dsimp only [v]
    simp [hn0]
  rw [hvn] at heq
  rw [he, hRB, show 2 * x / 2 = x by ring, show B + -a = D by dsimp only [B]; ring] at heq
  simpa only [compSum, sub_neg_eq_add] using heq.symm

-- The Gibonacci recurrence over `ℂ`; same statement as the private `cast_gibonacci_add_two`
-- in `MathlibExt.NumberTheory.GibonacciCompositionSum`, which cannot be imported.
private lemma cast_gibonacci_add_two (y z : ℤ) (k : ℕ) :
    (gibonacciNumber y z (k + 2) : ℂ) =
      (gibonacciNumber y z (k + 1) : ℂ) + gibonacciNumber y z k := by
  have h : gibonacciNumber y z (k + 2) =
      gibonacciNumber y z (k + 1) + gibonacciNumber y z k := rfl
  exact_mod_cast h

-- Translates of a Gibonacci sequence as composition sums, for any shift with nonzero
-- denominators. This generalizes `gibonacci_add_eq_composition_sum` (which requires
-- `m ≥ 3`) following its proof, for the small shifts below.
private theorem gibonacci_add_eq_composition_sum_of_ne (y z : ℤ) (m : ℕ) (D : ℂ)
    (hD : D ^ 2 = (-1) ^ m * ((y : ℂ) ^ 2 + y * z - z ^ 2))
    (hb : (gibonacciNumber y z (m + 1) : ℂ) ≠ 0)
    (hB : (gibonacciNumber y z m : ℂ) + D ≠ 0)
    (hA : (gibonacciNumber y z (m + 2) : ℂ) + gibonacciNumber y z m + 2 * D ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) :
    (gibonacciNumber y z (n + m) : ℂ) =
      ((gibonacciNumber y z (m + 2) : ℂ) + gibonacciNumber y z m + 2 * D) ^ (n - 1) /
        ((gibonacciNumber y z (m + 1) : ℂ) ^ ((n : ℤ) - 2) *
          ((gibonacciNumber y z m : ℂ) + D) ^ n) *
      ∑ c : Composition n,
        (-((gibonacciNumber y z m : ℂ) + D) ^ 2 /
          ((gibonacciNumber y z (m + 2) : ℂ) + gibonacciNumber y z m + 2 * D)) ^
            (n - c.length) *
        ∏ i : Fin c.length, (D * (c.blocksFun i : ℂ) + gibonacciNumber y z m) := by
  let g (k : ℕ) := (gibonacciNumber y z (k + m) : ℂ)
  let a := (gibonacciNumber y z m : ℂ)
  let b := (gibonacciNumber y z (m + 1) : ℂ)
  let B := a + D
  let A := b + 2 * B
  let x := -B ^ 2 / A
  have hnext : (gibonacciNumber y z (m + 2) : ℂ) = b + a :=
    cast_gibonacci_add_two y z m
  have hg (k : ℕ) : g (k + 2) = g (k + 1) + g k := by
    simpa only [g, add_right_comm k] using cast_gibonacci_add_two y z (k + m)
  have hCassini : (gibonacciNumber y z (m + 2) : ℂ) * a - b ^ 2 =
      (-1 : ℂ) ^ (m + 1) * ((z : ℂ) ^ 2 - y * z - y ^ 2) := by
    have h := gibonacci_cassini_of_pos y z (m + 1) (by omega)
    rw [Nat.add_sub_cancel] at h
    dsimp only [a, b]
    exact_mod_cast h
  have hD' : D ^ 2 = a ^ 2 + a * b - b ^ 2 := by
    rw [hnext, pow_succ] at hCassini
    linear_combination hD - hCassini
  have hb' : b ≠ 0 := hb
  have hB' : B ≠ 0 := hB
  have hA' : A ≠ 0 := by
    have hAe : A = b + a + a + 2 * D := by dsimp only [A, B]; ring
    rw [hAe]
    rw [hnext] at hA
    exact hA
  have hscaled := scaledCompSum 1 1 a b D (by simpa only [one_mul] using hD')
    one_ne_zero hb' hB' (by simpa only [one_mul, A, B] using hA') g
    (by simp only [g, b, add_comm 1 m])
    (by simpa only [g, one_mul, add_comm 2 m] using hnext)
    (by simpa only [one_mul] using hg) n hn
  simp only [one_mul] at hscaled
  change compSum D a x n = A / b ^ 2 * (b * B / A) ^ n * g n at hscaled
  have hsum :
      (∑ c : Composition n, x ^ (n - c.length) *
        ∏ i : Fin c.length, (D * (c.blocksFun i : ℂ) + a)) = compSum D a x n := rfl
  rw [hnext, show b + a + a + 2 * D = A by dsimp only [A, B]; ring]
  change g n = A ^ (n - 1) / (b ^ ((n : ℤ) - 2) * B ^ n) * _
  have hfactor : A ^ (n - 1) / (b ^ ((n : ℤ) - 2) * B ^ n) * (A / b ^ 2 * (b * B / A) ^ n) =
      1 := by
    rw [zpow_sub₀ hb', zpow_natCast, zpow_ofNat, div_pow, mul_pow]
    conv in A ^ n => rw [show A ^ n = A ^ (n - 1) * A by
      rw [← pow_succ, Nat.sub_add_cancel hn]]
    field_simp [hb', hA', hB']
  rw [hsum, hscaled, ← mul_assoc, hfactor, one_mul]

-- Gibonacci numbers starting from 2 and 1 are the Lucas numbers.
private lemma gibonacci_two_one_eq_lucas (k : ℕ) :
    gibonacciNumber 2 1 k = (lucasNumber k : ℤ) := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih1 ih2 =>
    have g : gibonacciNumber 2 1 (k + 2) =
        gibonacciNumber 2 1 (k + 1) + gibonacciNumber 2 1 k := rfl
    have l : (lucasNumber (k + 2) : ℤ) =
        (lucasNumber (k + 1) : ℤ) + lucasNumber k := by
      have hl : lucasNumber (k + 2) = lucasNumber (k + 1) + lucasNumber k := rfl
      rw [hl, Nat.cast_add]
    rw [g, l, ih1, ih2]

end fib_lucas_add_eq_composition_sum

open fib_lucas_add_eq_composition_sum in
/-- **Fibonacci and Lucas translates as composition sums.** Let $F_k$ be the Fibonacci numbers and
$L_k$ the Lucas numbers, let $m \ge 0$ and $n \ge 1$, and write $\sum_c$ for the sum over all
compositions $c = (c_1, \dots, c_r)$ of $n$ (tuples of positive integers with
$c_1 + \dots + c_r = n$), where $r$ is the number of parts of $c$. For every complex number
$\lambda$ with $\lambda^2 = (-1)^{m+1}$, and with $\lambda = 1$ if $m = 1$,
$$F_{n+m} = \frac{(L_{m+1} + 2\lambda)^{n-1}}{F_{m+1}^{n-2} (F_m + \lambda)^n} \sum_c
\left(-\frac{(F_m + \lambda)^2}{L_{m+1} + 2\lambda}\right)^{n-r}
\prod_{j=1}^{r} (\lambda c_j + F_m),$$
and for every complex number $\rho$ with $\rho^2 = 5 (-1)^m$,
$$L_{n+m} = \frac{(L_{m+2} + L_m + 2\rho)^{n-1}}{L_{m+1}^{n-2} (L_m + \rho)^n} \sum_c
\left(-\frac{(L_m + \rho)^2}{L_{m+2} + L_m + 2\rho}\right)^{n-r}
\prod_{j=1}^{r} (\rho c_j + L_m).$$

These are identities (30) and (31) of the source.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Corollary 5 (`integers-2025-A97-cor-5`). -/
public theorem fib_lucas_add_eq_composition_sum (m n : ℕ) (hn : 1 ≤ n) :
    (∀ lam : ℂ, lam ^ 2 = (-1) ^ (m + 1) → (m = 1 → lam = 1) →
      (Nat.fib (n + m) : ℂ) =
        ((lucasNumber (m + 1) : ℂ) + 2 * lam) ^ (n - 1) /
          ((Nat.fib (m + 1) : ℂ) ^ ((n : ℤ) - 2) * ((Nat.fib m : ℂ) + lam) ^ n) *
        ∑ c : Composition n,
          (-((Nat.fib m : ℂ) + lam) ^ 2 / ((lucasNumber (m + 1) : ℂ) + 2 * lam)) ^
              (n - c.length) *
          ∏ j : Fin c.length, (lam * (c.blocksFun j : ℂ) + Nat.fib m)) ∧
    (∀ rho : ℂ, rho ^ 2 = 5 * (-1) ^ m →
      (lucasNumber (n + m) : ℂ) =
        ((lucasNumber (m + 2) : ℂ) + lucasNumber m + 2 * rho) ^ (n - 1) /
          ((lucasNumber (m + 1) : ℂ) ^ ((n : ℤ) - 2) * ((lucasNumber m : ℂ) + rho) ^ n) *
        ∑ c : Composition n,
          (-((lucasNumber m : ℂ) + rho) ^ 2 /
            ((lucasNumber (m + 2) : ℂ) + lucasNumber m + 2 * rho)) ^ (n - c.length) *
          ∏ j : Fin c.length, (rho * (c.blocksFun j : ℂ) + lucasNumber m)) := by
  constructor
  · intro lam hlam hlam1
    by_cases hm : 3 ≤ m
    · have hD : lam ^ 2 = (-1) ^ m * ((((0 : ℤ) : ℂ)) ^ 2 + ((0 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) -
          (((1 : ℤ) : ℂ)) ^ 2) := by
        have h1 : ((((0 : ℤ) : ℂ)) ^ 2 + ((0 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) -
            (((1 : ℤ) : ℂ)) ^ 2) = -1 := by
          norm_num
        have h2 : (-1 : ℂ) ^ (m + 1) = (-1) ^ m * -1 := pow_succ (-1) m
        rw [h1, ← h2]
        exact hlam
      have h := gibonacci_add_eq_composition_sum 0 1 (by decide) (by decide)
        (Or.inr (by decide)) m hm lam hD n hn
      simp only [gibonacci_zero_one_eq_fib, Int.cast_natCast] at h
      have hL := lucasNumber_add_one_eq_fib_add_fib m
      have hA : (Nat.fib (m + 2) : ℂ) + (Nat.fib m : ℂ) = (lucasNumber (m + 1) : ℂ) := by
        rw [hL, Nat.cast_add]
        ring
      rw [hA] at h
      exact h
    · have hm3 : m < 3 := by omega
      revert hlam hlam1
      interval_cases m
      · intro hlam _
        have e0 : gibonacciNumber 0 1 0 = 0 := by decide
        have e1 : gibonacciNumber 0 1 1 = 1 := by decide
        have e2 : gibonacciNumber 0 1 2 = 1 := by decide
        have hD : lam ^ 2 = (-1 : ℂ) ^ 0 * ((((0 : ℤ) : ℂ)) ^ 2 + ((0 : ℤ) : ℂ) *
            ((1 : ℤ) : ℂ) - (((1 : ℤ) : ℂ)) ^ 2) := by
          have hpow : (-1 : ℂ) ^ 0 * ((((0 : ℤ) : ℂ)) ^ 2 + ((0 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) -
              (((1 : ℤ) : ℂ)) ^ 2) = (-1) ^ (0 + 1) := by
            norm_num
          rw [hpow]
          exact hlam
        have hb : (gibonacciNumber 0 1 (0 + 1) : ℂ) ≠ 0 := by
          rw [e1]
          norm_num
        have hlam_ne : lam ≠ 0 := by
          intro hz
          rw [hz] at hlam
          norm_num at hlam
        have hB : (gibonacciNumber 0 1 0 : ℂ) + lam ≠ 0 := by
          simpa [e0] using hlam_ne
        have hA : (gibonacciNumber 0 1 (0 + 2) : ℂ) + gibonacciNumber 0 1 0 + 2 * lam ≠ 0 := by
          rw [e2, e0]
          simp only [Int.cast_one, Int.cast_zero, add_zero]
          intro hz
          have h2 : lam = -1 / 2 := by linear_combination (1 / 2 : ℂ) * hz
          rw [h2] at hlam
          norm_num at hlam
        have h := gibonacci_add_eq_composition_sum_of_ne 0 1 0 lam hD hb hB hA n hn
        simp only [gibonacci_zero_one_eq_fib, Int.cast_natCast] at h
        have hL := lucasNumber_add_one_eq_fib_add_fib 0
        have hAconv : (Nat.fib (0 + 2) : ℂ) + (Nat.fib 0 : ℂ) = (lucasNumber (0 + 1) : ℂ) := by
          rw [hL, Nat.cast_add]
          ring
        rw [hAconv] at h
        exact h
      · intro hlam hlam1
        have hlam1' : lam = 1 := hlam1 rfl
        subst hlam1'
        have e1 : gibonacciNumber 0 1 1 = 1 := by decide
        have e2 : gibonacciNumber 0 1 2 = 1 := by decide
        have e3 : gibonacciNumber 0 1 3 = 2 := by decide
        have hD : (1 : ℂ) ^ 2 = (-1 : ℂ) ^ 1 * ((((0 : ℤ) : ℂ)) ^ 2 + ((0 : ℤ) : ℂ) *
            ((1 : ℤ) : ℂ) - (((1 : ℤ) : ℂ)) ^ 2) := by
          norm_num
        have hb : (gibonacciNumber 0 1 (1 + 1) : ℂ) ≠ 0 := by
          rw [e2]
          norm_num
        have hB : (gibonacciNumber 0 1 1 : ℂ) + 1 ≠ 0 := by
          rw [e1]
          norm_num
        have hA : (gibonacciNumber 0 1 (1 + 2) : ℂ) + gibonacciNumber 0 1 1 + 2 * 1 ≠ 0 := by
          rw [e3, e1]
          norm_num
        have h := gibonacci_add_eq_composition_sum_of_ne 0 1 1 1 hD hb hB hA n hn
        simp only [gibonacci_zero_one_eq_fib, Int.cast_natCast] at h
        have hL := lucasNumber_add_one_eq_fib_add_fib 1
        have hAconv : (Nat.fib (1 + 2) : ℂ) + (Nat.fib 1 : ℂ) = (lucasNumber (1 + 1) : ℂ) := by
          rw [hL, Nat.cast_add]
          ring
        rw [hAconv] at h
        exact h
      · intro hlam _
        have e2 : gibonacciNumber 0 1 2 = 1 := by decide
        have e3 : gibonacciNumber 0 1 3 = 2 := by decide
        have e4 : gibonacciNumber 0 1 4 = 3 := by decide
        have hD : lam ^ 2 = (-1 : ℂ) ^ 2 * ((((0 : ℤ) : ℂ)) ^ 2 + ((0 : ℤ) : ℂ) *
            ((1 : ℤ) : ℂ) - (((1 : ℤ) : ℂ)) ^ 2) := by
          have hpow : (-1 : ℂ) ^ 2 * ((((0 : ℤ) : ℂ)) ^ 2 + ((0 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) -
              (((1 : ℤ) : ℂ)) ^ 2) = (-1) ^ (2 + 1) := by
            norm_num
          rw [hpow]
          exact hlam
        have hb : (gibonacciNumber 0 1 (2 + 1) : ℂ) ≠ 0 := by
          rw [e3]
          norm_num
        have hB : (gibonacciNumber 0 1 2 : ℂ) + lam ≠ 0 := by
          rw [e2]
          simp only [Int.cast_one]
          intro hz
          have h1 : lam = -1 := by linear_combination hz
          rw [h1] at hlam
          norm_num at hlam
        have hA : (gibonacciNumber 0 1 (2 + 2) : ℂ) + gibonacciNumber 0 1 2 + 2 * lam ≠ 0 := by
          rw [e4, e2]
          simp only [Int.cast_one]
          intro hz
          have h2 : lam = -2 := by linear_combination (1 / 2 : ℂ) * hz
          rw [h2] at hlam
          norm_num at hlam
        have h := gibonacci_add_eq_composition_sum_of_ne 0 1 2 lam hD hb hB hA n hn
        simp only [gibonacci_zero_one_eq_fib, Int.cast_natCast] at h
        have hL := lucasNumber_add_one_eq_fib_add_fib 2
        have hAconv : (Nat.fib (2 + 2) : ℂ) + (Nat.fib 2 : ℂ) = (lucasNumber (2 + 1) : ℂ) := by
          rw [hL, Nat.cast_add]
          ring
        rw [hAconv] at h
        exact h
  · intro rho hrho
    by_cases hm : 3 ≤ m
    · have hD : rho ^ 2 = (-1) ^ m * ((((2 : ℤ) : ℂ)) ^ 2 + ((2 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) -
          (((1 : ℤ) : ℂ)) ^ 2) := by
        have h1 : ((((2 : ℤ) : ℂ)) ^ 2 + ((2 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) -
            (((1 : ℤ) : ℂ)) ^ 2) = 5 := by
          norm_num
        rw [h1]
        linear_combination hrho
      have h := gibonacci_add_eq_composition_sum 2 1 (by decide) (by decide)
        (Or.inl (by decide)) m hm rho hD n hn
      simp only [gibonacci_two_one_eq_lucas, Int.cast_natCast] at h
      exact h
    · have hm3 : m < 3 := by omega
      revert hrho
      interval_cases m
      · intro hrho
        have e0 : gibonacciNumber 2 1 0 = 2 := by decide
        have e1 : gibonacciNumber 2 1 1 = 1 := by decide
        have e2 : gibonacciNumber 2 1 2 = 3 := by decide
        have hD : rho ^ 2 = (-1 : ℂ) ^ 0 * ((((2 : ℤ) : ℂ)) ^ 2 + ((2 : ℤ) : ℂ) *
            ((1 : ℤ) : ℂ) - (((1 : ℤ) : ℂ)) ^ 2) := by
          have hpow : (-1 : ℂ) ^ 0 * ((((2 : ℤ) : ℂ)) ^ 2 + ((2 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) -
              (((1 : ℤ) : ℂ)) ^ 2) = 5 * (-1) ^ 0 := by
            norm_num
          rw [hpow]
          exact hrho
        have hb : (gibonacciNumber 2 1 (0 + 1) : ℂ) ≠ 0 := by
          rw [e1]
          norm_num
        have hB : (gibonacciNumber 2 1 0 : ℂ) + rho ≠ 0 := by
          rw [e0]
          intro hz
          have hr : rho = -2 := by linear_combination hz
          rw [hr] at hrho
          norm_num at hrho
        have hA : (gibonacciNumber 2 1 (0 + 2) : ℂ) + gibonacciNumber 2 1 0 + 2 * rho ≠ 0 := by
          rw [e2, e0]
          intro hz
          have hr : rho = -5 / 2 := by linear_combination (1 / 2 : ℂ) * hz
          rw [hr] at hrho
          norm_num at hrho
        have h := gibonacci_add_eq_composition_sum_of_ne 2 1 0 rho hD hb hB hA n hn
        simp only [gibonacci_two_one_eq_lucas, Int.cast_natCast] at h
        exact h
      · intro hrho
        have e1 : gibonacciNumber 2 1 1 = 1 := by decide
        have e2 : gibonacciNumber 2 1 2 = 3 := by decide
        have e3 : gibonacciNumber 2 1 3 = 4 := by decide
        have hD : rho ^ 2 = (-1 : ℂ) ^ 1 * ((((2 : ℤ) : ℂ)) ^ 2 + ((2 : ℤ) : ℂ) *
            ((1 : ℤ) : ℂ) - (((1 : ℤ) : ℂ)) ^ 2) := by
          have hpow : (-1 : ℂ) ^ 1 * ((((2 : ℤ) : ℂ)) ^ 2 + ((2 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) -
              (((1 : ℤ) : ℂ)) ^ 2) = 5 * (-1) ^ 1 := by
            norm_num
          rw [hpow]
          exact hrho
        have hb : (gibonacciNumber 2 1 (1 + 1) : ℂ) ≠ 0 := by
          rw [e2]
          norm_num
        have hB : (gibonacciNumber 2 1 1 : ℂ) + rho ≠ 0 := by
          rw [e1]
          simp only [Int.cast_one]
          intro hz
          have hr : rho = -1 := by linear_combination hz
          rw [hr] at hrho
          norm_num at hrho
        have hA : (gibonacciNumber 2 1 (1 + 2) : ℂ) + gibonacciNumber 2 1 1 + 2 * rho ≠ 0 := by
          rw [e3, e1]
          simp only [Int.cast_one]
          intro hz
          have hr : rho = -5 / 2 := by linear_combination (1 / 2 : ℂ) * hz
          rw [hr] at hrho
          norm_num at hrho
        have h := gibonacci_add_eq_composition_sum_of_ne 2 1 1 rho hD hb hB hA n hn
        simp only [gibonacci_two_one_eq_lucas, Int.cast_natCast] at h
        exact h
      · intro hrho
        have e2 : gibonacciNumber 2 1 2 = 3 := by decide
        have e3 : gibonacciNumber 2 1 3 = 4 := by decide
        have e4 : gibonacciNumber 2 1 4 = 7 := by decide
        have hD : rho ^ 2 = (-1 : ℂ) ^ 2 * ((((2 : ℤ) : ℂ)) ^ 2 + ((2 : ℤ) : ℂ) *
            ((1 : ℤ) : ℂ) - (((1 : ℤ) : ℂ)) ^ 2) := by
          have hpow : (-1 : ℂ) ^ 2 * ((((2 : ℤ) : ℂ)) ^ 2 + ((2 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) -
              (((1 : ℤ) : ℂ)) ^ 2) = 5 * (-1) ^ 2 := by
            norm_num
          rw [hpow]
          exact hrho
        have hb : (gibonacciNumber 2 1 (2 + 1) : ℂ) ≠ 0 := by
          rw [e3]
          norm_num
        have hB : (gibonacciNumber 2 1 2 : ℂ) + rho ≠ 0 := by
          rw [e2]
          intro hz
          have hr : rho = -3 := by linear_combination hz
          rw [hr] at hrho
          norm_num at hrho
        have hA : (gibonacciNumber 2 1 (2 + 2) : ℂ) + gibonacciNumber 2 1 2 + 2 * rho ≠ 0 := by
          rw [e4, e2]
          intro hz
          have hr : rho = -5 := by linear_combination (1 / 2 : ℂ) * hz
          rw [hr] at hrho
          norm_num at hrho
        have h := gibonacci_add_eq_composition_sum_of_ne 2 1 2 rho hD hb hB hA n hn
        simp only [gibonacci_two_one_eq_lucas, Int.cast_natCast] at h
        exact h

end

end MetaMathlibExt
