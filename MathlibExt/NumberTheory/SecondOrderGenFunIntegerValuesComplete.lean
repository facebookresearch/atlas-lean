/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Int.ModEq
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.SecondOrderGenFunIntegerValuesExistsSmallSecondOrderMValueOfNeg
public import MathlibExt.NumberTheory.SecondOrderGenValueFamily
public import MathlibExt.NumberTheory.SecondOrderGenValueNeighbors
public import MathlibExt.NumberTheory.SecondOrderGenValueTrivialFamilies
public import MathlibExt.NumberTheory.SecondOrderMValue
public import MathlibExt.NumberTheory.SecondOrderMValueSmallNonneg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer values of generating functions of `A_{n+1} = p A_n + A_{n-1}`

Proves the remaining four statements from Luu Ba Thang and Nguyen Duy Nguyen, *Integer Values of
Generating Functions for a Type of Second-Order Linear Recurrence Sequence*, Journal of Integer
Sequences 28 (2025), Article 25.8.3:

* `secondOrderGenValue_algorithm` (Theorem 3): soundness and completeness of the finite-search
  algorithm for rational inputs where `A(x) = (a(1 - px) + bx) / (1 - px - x^2)` is an integer,
  assuming `p ≠ 0` and `(a, b) ≠ (0, 0)`.
* `secondOrderGenValue_zero_one_integer_set` (Corollary 13): for `p ≠ 0`, the rational inputs
  where `x / (1 - px - x^2)` is an integer are precisely
  `{A^{(0,1)}_n / A^{(0,1)}_{n+1} : n ∈ ℤ, n ≠ -1}`.
* `secondOrderGenValue_lucasU` (Corollary 14): for `p ≠ 0`, the integer values taken by
  `x / (1 - px - x^2)` on `ℚ` are precisely its values at the Lucas ratios `U_n / U_{n+1}` for
  `n ∈ ℕ`.
* `secondOrderGenValue_one_one_families` (Corollary 15): for `p ≠ 0`, every rational input where
  `(1 - px + x) / (1 - px - x^2)` is an integer belongs to the `(0, 1)` or `(-1, 1)` family.
-/

set_option autoImplicit false

namespace MetaMathlibExt

@[expose] public section

private theorem exists_intCast_eq_of_sq_eq_aux {x : ℚ} {n : ℤ} (h : x ^ 2 = n) :
    ∃ z : ℤ, x = z := by
  have hden : x.den = 1 := by
    have hmul : (x.num : ℚ) ^ 2 = (n : ℚ) * (x.den : ℚ) ^ 2 := by
      have := congrArg (· * (x.den : ℚ) ^ 2) h
      rw [← mul_pow, Rat.mul_den_eq_num] at this
      simpa using this
    have hint : x.num ^ 2 = n * (x.den : ℤ) ^ 2 := by exact_mod_cast hmul
    have hdvd : (x.den : ℤ) ∣ x.num * x.num := ⟨n * x.den, by linarith⟩
    have hcop : IsCoprime (x.den : ℤ) x.num :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact x.reduced)
    have h1 : (x.den : ℤ) ∣ x.num := hcop.dvd_of_dvd_mul_left hdvd
    have h2 : x.den ∣ x.num.natAbs := Int.natCast_dvd.mp h1
    have h3 : x.den ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd h2 dvd_rfl
    rw [x.reduced] at h3
    exact Nat.dvd_one.mp h3
  exact ⟨x.num, (Rat.intCast_num_of_den_eq_one hden).symm⟩

private theorem secondOrderBiSeq_den_ne_zero {p r s : ℤ} (hp : p ≠ 0) (hrs : (r, s) ≠ (0, 0)) :
    s ^ 2 - p * r * s - r ^ 2 ≠ 0 := by
  intro h
  have h1 : (2 * s - p * r) ^ 2 = (p ^ 2 + 4) * r ^ 2 := by linarith
  by_cases hr : r = 0
  · subst hr
    have hs : s = 0 := by nlinarith [sq_nonneg s]
    exact hrs (Prod.ext rfl hs)
  · have hsq : ∃ m : ℤ, m ^ 2 = p ^ 2 + 4 := by
      let q : ℚ := (2 * s - p * r : ℤ) / (r : ℤ)
      have hq : q ^ 2 = ((p ^ 2 + 4 : ℤ) : ℚ) := by
        dsimp [q]
        have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hrq)]
        exact_mod_cast h1
      obtain ⟨m, hm⟩ := exists_intCast_eq_of_sq_eq_aux hq
      refine ⟨m, ?_⟩
      have : ((m ^ 2 : ℤ) : ℚ) = ((p ^ 2 + 4 : ℤ) : ℚ) := by
        rw [Int.cast_pow, ← hm, hq]
      exact_mod_cast this
    obtain ⟨m, hm⟩ := hsq
    have hm_abs : m.natAbs ^ 2 = p.natAbs ^ 2 + 4 := by
      have : (m.natAbs : ℤ) ^ 2 = (p.natAbs : ℤ) ^ 2 + 4 := by
        simpa only [Int.natAbs_sq] using hm
      exact_mod_cast this
    have hp_pos : 1 ≤ p.natAbs := Int.natAbs_pos.mpr hp
    have hlt1 : p.natAbs < m.natAbs := by
      by_contra hle; push Not at hle
      have : m.natAbs ^ 2 ≤ p.natAbs ^ 2 := by
        simpa only [sq] using Nat.mul_le_mul hle hle
      omega
    have hlt2 : m.natAbs < p.natAbs + 2 := by
      by_contra hle; push Not at hle
      have : (p.natAbs + 2) ^ 2 ≤ m.natAbs ^ 2 := by
        simpa only [sq] using Nat.mul_le_mul hle hle
      have hexp : (p.natAbs + 2) ^ 2 = p.natAbs ^ 2 + 4 * p.natAbs + 4 := by ring
      omega
    have heq : m.natAbs = p.natAbs + 1 := by omega
    rw [heq] at hm_abs
    have hexp : (p.natAbs + 1) ^ 2 = p.natAbs ^ 2 + 2 * p.natAbs + 1 := by ring
    omega

private theorem one_sub_mul_sub_sq_ne_zero {p : ℤ} (hp : p ≠ 0) (x : ℚ) :
    1 - (p : ℚ) * x - x ^ 2 ≠ 0 := by
  have hden : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_nz
  have hD : (x.den : ℤ) ^ 2 - p * x.num * x.den - x.num ^ 2 ≠ 0 :=
    secondOrderBiSeq_den_ne_zero hp (fun h => hden (congrArg Prod.snd h))
  have hDq : ((x.den : ℚ) ^ 2 - p * x.num * x.den - x.num ^ 2) ≠ 0 := by exact_mod_cast hD
  have hxq : x = (x.num : ℚ) / x.den := (Rat.num_div_den x).symm
  rw [hxq]
  have hdq : (x.den : ℚ) ≠ 0 := by exact_mod_cast hden
  have hrew : 1 - (p : ℚ) * ((x.num : ℚ) / x.den) - ((x.num : ℚ) / x.den) ^ 2 =
      ((x.den : ℚ) ^ 2 - p * x.num * x.den - x.num ^ 2) / (x.den : ℚ) ^ 2 := by
    field_simp
  rw [hrew]
  exact div_ne_zero hDq (pow_ne_zero 2 hdq)

private theorem secondOrderBiSeq_shift (p r s : ℤ) (m n : ℤ) :
    secondOrderBiSeq p (secondOrderBiSeq p r s m) (secondOrderBiSeq p r s (m + 1)) n =
      secondOrderBiSeq p r s (m + n) := by
  let f : ℤ → ℤ := secondOrderBiSeq p (secondOrderBiSeq p r s m) (secondOrderBiSeq p r s (m + 1))
  let g : ℤ → ℤ := fun n => secondOrderBiSeq p r s (m + n)
  have hf : ∀ k : ℤ, f (k + 2) = p * f (k + 1) + f k := secondOrderBiSeq_add_two p _ _
  have hg : ∀ k : ℤ, g (k + 2) = p * g (k + 1) + g k := fun k => by
    dsimp [g]; rw [← add_assoc, ← add_assoc]; exact secondOrderBiSeq_add_two p r s (m + k)
  have h0 : f 0 = g 0 := by simp [f, g, secondOrderBiSeq]
  have h1 : f 1 = g 1 := by simp [f, g, secondOrderBiSeq]
  have hnat : ∀ k : ℕ, f k = g k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => exact h0
      | 1 => exact h1
      | k + 2 =>
        have hk0 := ih k (by omega)
        have hk1 := ih (k + 1) (by omega)
        have hL := hf k
        have hR := hg k
        have hc1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
        have hc2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
        rw [hc1] at hk1
        rw [hc2, hL, hR, hk0, hk1]
  have hneg : ∀ k : ℕ, f (-(k : ℤ)) = g (-(k : ℤ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => simpa using h0
      | 1 =>
        have hL := hf (-1)
        have hR := hg (-1)
        have e1 : (-1 : ℤ) + 1 = 0 := by omega
        have e2 : (-1 : ℤ) + 2 = 1 := by omega
        rw [e1, e2] at hL hR
        rw [h0, h1] at hL
        simpa only [Nat.cast_one] using (by linarith : f (-1) = g (-1))
      | k + 2 =>
        have hk0 := ih k (by omega)
        have hk1 := ih (k + 1) (by omega)
        have hL := hf (-((k + 2 : ℕ) : ℤ))
        have hR := hg (-((k + 2 : ℕ) : ℤ))
        have e1 : -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by omega
        have e2 : -((k + 2 : ℕ) : ℤ) + 2 = -(k : ℤ) := by omega
        rw [e1, e2] at hL hR
        rw [hk0, hk1] at hL
        linarith
  rcases n with k | k
  · exact hnat k
  · have hEq : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
    rw [hEq]
    exact hneg (k + 1)

private theorem secondOrderBiSeq_scale (p c r s : ℤ) (n : ℤ) :
    secondOrderBiSeq p (c * r) (c * s) n = c * secondOrderBiSeq p r s n := by
  let f : ℤ → ℤ := secondOrderBiSeq p (c * r) (c * s)
  let g : ℤ → ℤ := fun n => c * secondOrderBiSeq p r s n
  have hf : ∀ k : ℤ, f (k + 2) = p * f (k + 1) + f k := secondOrderBiSeq_add_two p _ _
  have hg : ∀ k : ℤ, g (k + 2) = p * g (k + 1) + g k := fun k => by
    dsimp [g]; rw [secondOrderBiSeq_add_two]; ring
  have h0 : f 0 = g 0 := by simp [f, g, secondOrderBiSeq, secondOrderFwd]
  have h1 : f 1 = g 1 := by simp [f, g, secondOrderBiSeq, secondOrderFwd]
  have hnat : ∀ k : ℕ, f k = g k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => exact h0
      | 1 => exact h1
      | k + 2 =>
        have hk0 := ih k (by omega)
        have hk1 := ih (k + 1) (by omega)
        have hL := hf k
        have hR := hg k
        have hc1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
        have hc2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
        rw [hc1] at hk1
        rw [hc2, hL, hR, hk0, hk1]
  have hneg : ∀ k : ℕ, f (-(k : ℤ)) = g (-(k : ℤ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => simpa using h0
      | 1 =>
        have hL := hf (-1)
        have hR := hg (-1)
        have e1 : (-1 : ℤ) + 1 = 0 := by omega
        have e2 : (-1 : ℤ) + 2 = 1 := by omega
        rw [e1, e2] at hL hR
        rw [h0, h1] at hL
        simpa only [Nat.cast_one] using (by linarith : f (-1) = g (-1))
      | k + 2 =>
        have hk0 := ih k (by omega)
        have hk1 := ih (k + 1) (by omega)
        have hL := hf (-((k + 2 : ℕ) : ℤ))
        have hR := hg (-((k + 2 : ℕ) : ℤ))
        have e1 : -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by omega
        have e2 : -((k + 2 : ℕ) : ℤ) + 2 = -(k : ℤ) := by omega
        rw [e1, e2] at hL hR
        rw [hk0, hk1] at hL
        linarith
  rcases n with k | k
  · exact hnat k
  · have hEq : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
    rw [hEq]
    exact hneg (k + 1)

private theorem secondOrderBiSeq_gcd (p r s : ℤ) (hrs : Int.gcd r s = 1) (n : ℤ) :
    Int.gcd (secondOrderBiSeq p r s n) (secondOrderBiSeq p r s (n + 1)) = 1 := by
  let A := secondOrderBiSeq p r s
  have hstep : ∀ k : ℤ, IsCoprime (A k) (A (k + 1)) ↔ IsCoprime (A (k + 1)) (A (k + 2)) := by
    intro k
    have hrec : A (k + 2) = p * A (k + 1) + A k := secondOrderBiSeq_add_two p r s k
    rw [hrec]
    constructor
    · intro h
      have := (isCoprime_comm.mp h).add_mul_left_right p
      convert this using 1
      ring
    · intro h
      have h' : IsCoprime (A (k + 1)) (A k) := by
        convert h.add_mul_left_right (-p) using 1
        ring
      exact isCoprime_comm.mp h'
  have h0 : IsCoprime (A 0) (A 1) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [A, secondOrderBiSeq, secondOrderFwd] using hrs
  have hnat : ∀ k : ℕ, IsCoprime (A k) (A ((k : ℤ) + 1)) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hc1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      have hc2 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by omega
      rw [hc1, hc2]
      exact (hstep k).mp ih
  have hneg : ∀ k : ℕ, IsCoprime (A (-(k : ℤ))) (A (-(k : ℤ) + 1)) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have e1 : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by omega
      have e2 : -((k + 1 : ℕ) : ℤ) + 2 = -(k : ℤ) + 1 := by omega
      have hs := (hstep (-((k + 1 : ℕ) : ℤ))).mpr
      rw [e1, e2] at hs
      rw [e1]
      exact hs ih
  rw [← Int.isCoprime_iff_gcd_eq_one]
  rcases n with k | k
  · exact hnat k
  · have hEq : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
    rw [hEq]
    exact hneg (k + 1)

private theorem mValue_sq_eq {a b p u v k : ℤ} (hp : p ≠ 0) (hv : v ≠ 0)
    (hk : secondOrderGenValue a b p ((u : ℚ) / v) = k) :
    secondOrderMValue a b p u v ^ 2 =
      ((k * p - a * p + b) ^ 2 - 4 * k * (a - k) : ℤ) := by
  have hvq : (v : ℚ) ≠ 0 := by exact_mod_cast hv
  have hD : (v : ℚ) ^ 2 - p * u * v - u ^ 2 ≠ 0 := by
    exact_mod_cast secondOrderBiSeq_den_ne_zero hp (fun h => hv (congrArg Prod.snd h))
  have hδ : 1 - (p : ℚ) * ((u : ℚ) / v) - ((u : ℚ) / v) ^ 2 ≠ 0 := by
    rw [show 1 - (p : ℚ) * ((u : ℚ) / v) - ((u : ℚ) / v) ^ 2 =
      ((v : ℚ) ^ 2 - p * u * v - u ^ 2) / v ^ 2 by field_simp]
    exact div_ne_zero hD (pow_ne_zero 2 hvq)
  have hval : secondOrderGenValue a b p ((u : ℚ) / v) =
      v * (a * v - a * p * u + b * u) / (v ^ 2 - p * u * v - u ^ 2) := by
    unfold secondOrderGenValue
    rw [div_eq_div_iff hδ hD]
    field_simp
  push_cast
  rw [← hk, hval]
  unfold secondOrderMValue
  generalize hDdef : (v : ℚ) ^ 2 - p * u * v - u ^ 2 = D at hD ⊢
  field_simp
  rw [← hDdef]
  ring

private theorem isInSecondOrderFamily_of_shift {p r s : ℤ} (hs : s ≠ 0)
    (hrs : Int.gcd r s = 1) (n₀ : ℤ) (hv : secondOrderBiSeq p r s (n₀ + 1) ≠ 0) :
    IsInSecondOrderFamily p
      ((secondOrderBiSeq p r s n₀ : ℚ) / secondOrderBiSeq p r s (n₀ + 1)) ((r : ℚ) / s) := by
  set u := secondOrderBiSeq p r s n₀
  set v := secondOrderBiSeq p r s (n₀ + 1)
  set x' : ℚ := (u : ℚ) / v
  have hcop : Int.gcd u v = 1 := secondOrderBiSeq_gcd p r s hrs n₀
  have hscale : ∃ c : ℤ, c ≠ 0 ∧ u = c * x'.num ∧ v = c * x'.den := by
    have hnum_den : (u : ℚ) * x'.den = (x'.num : ℚ) * v := by
      have hvq : (v : ℚ) ≠ 0 := by exact_mod_cast hv
      have hx' : (x'.num : ℚ) / x'.den = (u : ℚ) / v := by
        rw [Rat.num_div_den]
      have hdq : (x'.den : ℚ) ≠ 0 := by exact_mod_cast x'.den_nz
      rw [div_eq_div_iff hdq hvq] at hx'
      linarith
    have hint : u * x'.den = x'.num * v := by exact_mod_cast hnum_den
    have hdvd1 : (x'.den : ℤ) ∣ v := by
      have hcop' : IsCoprime (x'.den : ℤ) x'.num :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact x'.reduced)
      exact hcop'.dvd_of_dvd_mul_left ⟨u, by linarith⟩
    obtain ⟨c, hc⟩ := hdvd1
    have hc0 : c ≠ 0 := by
      intro h; rw [h, mul_zero] at hc; exact hv hc
    refine ⟨c, hc0, ?_, by linarith⟩
    have hden0 : (x'.den : ℤ) ≠ 0 := by exact_mod_cast x'.den_nz
    have : u * x'.den = (c * x'.num) * x'.den := by rw [hc] at hint; linarith
    exact mul_right_cancel₀ hden0 this
  obtain ⟨c, hc0, hu_eq, hv_eq⟩ := hscale
  refine ⟨-n₀, ?_, ?_⟩
  · have hA : secondOrderBiSeq p u v (-n₀ + 1) = s := by
      have := secondOrderBiSeq_shift p r s n₀ (-n₀ + 1)
      simpa [u, v, secondOrderBiSeq, secondOrderFwd] using this
    rw [hu_eq, hv_eq, secondOrderBiSeq_scale] at hA
    intro h0
    rw [h0, mul_zero] at hA
    exact hs hA.symm
  · have hA0 : secondOrderBiSeq p u v (-n₀) = r := by
      have := secondOrderBiSeq_shift p r s n₀ (-n₀)
      simpa [u, v, secondOrderBiSeq, secondOrderFwd] using this
    have hA1 : secondOrderBiSeq p u v (-n₀ + 1) = s := by
      have := secondOrderBiSeq_shift p r s n₀ (-n₀ + 1)
      simpa [u, v, secondOrderBiSeq, secondOrderFwd] using this
    rw [hu_eq, hv_eq, secondOrderBiSeq_scale] at hA0 hA1
    have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
    have h0q : (c : ℚ) * secondOrderBiSeq p x'.num x'.den (-n₀) = r := by exact_mod_cast hA0
    have h1q : (c : ℚ) * secondOrderBiSeq p x'.num x'.den (-n₀ + 1) = s := by exact_mod_cast hA1
    rw [← h0q, ← h1q, mul_div_mul_left _ _ hcq]

/-- **Algorithm for integer values of a second-order generating function.** Let $a, b, p$ be
integers with $p \ne 0$ and $(a, b) \ne (0, 0)$, let $A(x) = \frac{a(1 - px) + bx}{1 - px - x^2}$
for rational $x$, and for integers $r, s$ let $A^{(r,s)}$ be the two-sided integer sequence with
$A^{(r,s)}_0 = r$, $A^{(r,s)}_1 = s$ and $A^{(r,s)}_{n+2} = pA^{(r,s)}_{n+1} + A^{(r,s)}_n$ for all
integers $n$. Put $E = abp^3 + (a^2 - b^2)p^2$, and let $B = E/(p^2 + 4)$ if $E \ge 0$ and
$B = -abp + b^2 - a^2$ if $E < 0$. (Soundness) If $M$ and $k$ are integers with $k \ne 0$ and
$M^2 = (kp - ap + b)^2 - 4k(a - k)$, then $A(x)$ is an integer for both
$x = (ap - kp - b + M)/(2k)$ and $x = (ap - kp - b - M)/(2k)$. (Completeness) If $x$ is a
rational number for which $A(x)$ is an integer, then at least one of the following holds: there
is an integer $n$ with $A^{(0,1)}_{n+1} \ne 0$ and $x = A^{(0,1)}_n / A^{(0,1)}_{n+1}$; there is
an integer $n$ with $A^{(-b,a)}_{n+1} \ne 0$ and $x = A^{(-b,a)}_n / A^{(-b,a)}_{n+1}$; or there
are integers $M, N, k$ with $M^2 \le B$, $M^2 + (p^2 + 2)MN + N^2 = E$, $k \ne 0$ and
$M^2 = (kp - ap + b)^2 - 4k(a - k)$, and a rational number
$x' \in \{(ap - kp - b + M)/(2k), (ap - kp - b - M)/(2k)\}$ such that $x$ lies in the family of
$x'$: writing $x' = u/v$ in lowest terms with $v > 0$, there is an integer $n$ with
$A^{(u,v)}_{n+1} \ne 0$ and $x = A^{(u,v)}_n / A^{(u,v)}_{n+1}$.

The bound $M^2 \le B$ is the condition $|M| \le \sqrt{B}$ of the source.

Source: Luu Ba Thang and Nguyen Duy Nguyen, *Integer Values of Generating Functions for a Type of
Second-Order Linear Recurrence Sequence*, Journal of Integer Sequences 28 (2025),
Article 25.8.3, Theorem 3 (`jis-2025-25.8.3-thm-3`). -/
public theorem secondOrderGenValue_algorithm (a b p : ℤ) (hp : p ≠ 0) (hab : (a, b) ≠
    (0, 0)) :
    (∀ M k : ℤ, k ≠ 0 → M ^ 2 = (k * p - a * p + b) ^ 2 - 4 * k * (a - k) →
      ∀ x : ℚ, (x = (a * p - k * p - b + M) / (2 * k) ∨ x = (a * p - k * p - b - M) / (2 * k)) →
        ∃ z : ℤ, secondOrderGenValue a b p x = z) ∧
    ∀ x : ℚ, (∃ z : ℤ, secondOrderGenValue a b p x = z) →
      (∃ n : ℤ, secondOrderBiSeq p 0 1 (n + 1) ≠ 0 ∧
        x = (secondOrderBiSeq p 0 1 n : ℚ) / secondOrderBiSeq p 0 1 (n + 1)) ∨
      (∃ n : ℤ, secondOrderBiSeq p (-b) a (n + 1) ≠ 0 ∧
        x = (secondOrderBiSeq p (-b) a n : ℚ) / secondOrderBiSeq p (-b) a (n + 1)) ∨
      ∃ M N k : ℤ,
        ((M : ℝ) ^ 2 ≤ if 0 ≤ a * b * p ^ 3 + (a ^ 2 - b ^ 2) * p ^ 2 then
          ((a * b * p ^ 3 + (a ^ 2 - b ^ 2) * p ^ 2 : ℤ) : ℝ) / (p ^ 2 + 4)
          else ((-a * b * p + b ^ 2 - a ^ 2 : ℤ) : ℝ)) ∧
        M ^ 2 + (p ^ 2 + 2) * M * N + N ^ 2 = a * b * p ^ 3 + (a ^ 2 - b ^ 2) * p ^ 2 ∧
        k ≠ 0 ∧ M ^ 2 = (k * p - a * p + b) ^ 2 - 4 * k * (a - k) ∧
        ∃ x' : ℚ, (x' = (a * p - k * p - b + M) / (2 * k) ∨
          x' = (a * p - k * p - b - M) / (2 * k)) ∧ IsInSecondOrderFamily p x' x := by
  constructor
  · intro M k hk hM x hx
    refine ⟨k, ?_⟩
    unfold secondOrderGenValue
    rw [div_eq_iff (one_sub_mul_sub_sq_ne_zero hp x)]
    have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    have hMq : (M : ℚ) ^ 2 = ((k : ℚ) * p - a * p + b) ^ 2 - 4 * k * (a - k) := by
      exact_mod_cast hM
    have h2x : (2 * (k : ℚ) * x - (a * p - k * p - b)) ^ 2 = (M : ℚ) ^ 2 := by
      rcases hx with rfl | rfl <;> (field_simp [hkq]; ring)
    have h0 : 4 * (k : ℚ) *
        ((a : ℚ) * (1 - p * x) + b * x - k * (1 - p * x - x ^ 2)) = 0 := by
      linear_combination h2x + hMq
    have h4k : (4 : ℚ) * k ≠ 0 := mul_ne_zero (by norm_num) hkq
    have hdiff := (mul_eq_zero.mp h0).resolve_left h4k
    linarith
  · intro x hint
    set r : ℤ := x.num
    set s : ℤ := (x.den : ℤ)
    have hs : s ≠ 0 := Int.natCast_ne_zero.mpr x.den_nz
    have hrs : Int.gcd r s = 1 := by
      change Nat.gcd r.natAbs s.natAbs = 1
      simpa [r, s] using x.reduced.gcd_eq_one
    have hx_eq : x = (r : ℚ) / s := by simpa [r, s] using (Rat.num_div_den x).symm
    rw [hx_eq] at hint
    set A := secondOrderBiSeq p r s
    by_cases hzero : ∃ n₀ : ℤ, A n₀ = 0
    · left
      obtain ⟨n₀, hn₀⟩ := hzero
      have hcop : Int.gcd (A n₀) (A (n₀ + 1)) = 1 := secondOrderBiSeq_gcd p r s hrs n₀
      rw [hn₀] at hcop
      have hc : A (n₀ + 1) ≠ 0 := by
        intro h0; rw [h0] at hcop; simp at hcop
      have hA : ∀ k : ℤ, A (n₀ + k) = A (n₀ + 1) * secondOrderBiSeq p 0 1 k := by
        intro k
        have h1 : secondOrderBiSeq p (A n₀) (A (n₀ + 1)) k = A (n₀ + k) :=
          secondOrderBiSeq_shift p r s n₀ k
        rw [hn₀] at h1
        have h2 := secondOrderBiSeq_scale p (A (n₀ + 1)) 0 1 k
        simp only [mul_zero, mul_one] at h2
        rw [← h1, h2]
      refine ⟨-n₀, ?_, ?_⟩
      · have h1 := hA (-n₀ + 1)
        simp only [add_neg_cancel_left] at h1
        intro h0
        rw [h0, mul_zero] at h1
        exact hs (by simpa [A, secondOrderBiSeq, secondOrderFwd] using h1)
      · have h0 := hA (-n₀)
        have h1 := hA (-n₀ + 1)
        simp only [add_neg_cancel, add_neg_cancel_left] at h0 h1
        have h0' : (r : ℚ) = (A (n₀ + 1) : ℚ) * secondOrderBiSeq p 0 1 (-n₀) := by
          exact_mod_cast (by simpa [A, secondOrderBiSeq, secondOrderFwd] using h0)
        have h1' : (s : ℚ) = (A (n₀ + 1) : ℚ) * secondOrderBiSeq p 0 1 (-n₀ + 1) := by
          exact_mod_cast (by simpa [A, secondOrderBiSeq, secondOrderFwd] using h1)
        have hcq : (A (n₀ + 1) : ℚ) ≠ 0 := by exact_mod_cast hc
        rw [hx_eq, h0', h1', mul_div_mul_left _ _ hcq]
    · push Not at hzero
      have hE_sign : 0 ≤ a * b * p ^ 3 + (a ^ 2 - b ^ 2) * p ^ 2 ↔
          0 ≤ a * b * p + a ^ 2 - b ^ 2 := by
        have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
        have hfac : a * b * p ^ 3 + (a ^ 2 - b ^ 2) * p ^ 2 =
            p ^ 2 * (a * b * p + a ^ 2 - b ^ 2) := by ring
        rw [hfac]
        exact mul_nonneg_iff_of_pos_left hp2
      have hsmall : ∃ n₀ : ℤ,
          ((secondOrderMValue a b p (A n₀) (A (n₀ + 1)) : ℝ) ^ 2 ≤
            if 0 ≤ a * b * p ^ 3 + (a ^ 2 - b ^ 2) * p ^ 2 then
              ((a * b * p ^ 3 + (a ^ 2 - b ^ 2) * p ^ 2 : ℤ) : ℝ) / (p ^ 2 + 4)
            else ((-a * b * p + b ^ 2 - a ^ 2 : ℤ) : ℝ)) := by
        by_cases hE : 0 ≤ a * b * p ^ 3 + (a ^ 2 - b ^ 2) * p ^ 2
        · have hnonneg := hE_sign.mp hE
          obtain ⟨n₀, hn₀⟩ :=
            exists_small_secondOrderMValue_of_nonneg a b p hp hnonneg r s hs hrs hint hzero
          refine ⟨n₀, ?_⟩
          simp only [hE, ↓reduceIte]
          have hB0 : 0 ≤ ((a * b * p ^ 3 + (a ^ 2 - b ^ 2) * p ^ 2 : ℤ) : ℝ) / (p ^ 2 + 4) := by
            have hE' : (0 : ℝ) ≤ (a * b * p ^ 3 + (a ^ 2 - b ^ 2) * p ^ 2 : ℤ) := by
              exact_mod_cast hE
            positivity
          calc
            (secondOrderMValue a b p (A n₀) (A (n₀ + 1)) : ℝ) ^ 2
                = |(secondOrderMValue a b p (A n₀) (A (n₀ + 1)) : ℝ)| ^ 2 := (sq_abs _).symm
            _ ≤ (√(((a * b * p ^ 3 + (a ^ 2 - b ^ 2) * p ^ 2 : ℤ) : ℝ) / (p ^ 2 + 4))) ^ 2 := by
                exact pow_le_pow_left₀ (abs_nonneg _) hn₀ 2
            _ = ((a * b * p ^ 3 + (a ^ 2 - b ^ 2) * p ^ 2 : ℤ) : ℝ) / (p ^ 2 + 4) :=
                Real.sq_sqrt hB0
        · have hneg : a * b * p + a ^ 2 - b ^ 2 < 0 := by
            have := mt hE_sign.mpr hE
            omega
          obtain ⟨n₀, hn₀⟩ :=
            exists_small_secondOrderMValue_of_neg a b p hp hneg r s hs hrs hint hzero
          refine ⟨n₀, ?_⟩
          simp only [hE, ↓reduceIte]
          have hB0 : (0 : ℝ) ≤ (-a * b * p + b ^ 2 - a ^ 2 : ℤ) := by
            exact_mod_cast (show (0 : ℤ) ≤ -a * b * p + b ^ 2 - a ^ 2 by linarith)
          have hB_eq : ((-a * b * p - a ^ 2 + b ^ 2 : ℤ) : ℝ) =
              ((-a * b * p + b ^ 2 - a ^ 2 : ℤ) : ℝ) := by
            congr 1; ring
          rw [hB_eq] at hn₀
          calc
            (secondOrderMValue a b p (A n₀) (A (n₀ + 1)) : ℝ) ^ 2
                = |(secondOrderMValue a b p (A n₀) (A (n₀ + 1)) : ℝ)| ^ 2 := (sq_abs _).symm
            _ ≤ (√((-a * b * p + b ^ 2 - a ^ 2 : ℤ) : ℝ)) ^ 2 := by
                exact pow_le_pow_left₀ (abs_nonneg _) hn₀ 2
            _ = (-a * b * p + b ^ 2 - a ^ 2 : ℤ) := Real.sq_sqrt hB0
      obtain ⟨n₀, hn₀⟩ := hsmall
      set u := A n₀
      set v := A (n₀ + 1)
      set w := A (n₀ + 2)
      have hv : v ≠ 0 := hzero (n₀ + 1)
      have hw : w ≠ 0 := hzero (n₀ + 2)
      have hk_ex := secondOrderGenValue_family_integer a b p hp r s hs hrs hint n₀ hv
      obtain ⟨k, hk⟩ := hk_ex
      by_cases hk0 : k = 0
      · right; left
        subst hk0
        have hval0 : (a : ℚ) * (1 - p * ((u : ℚ) / v)) + b * ((u : ℚ) / v) = 0 := by
          unfold secondOrderGenValue at hk
          have hδ := one_sub_mul_sub_sq_ne_zero hp ((u : ℚ) / v)
          rw [Int.cast_zero, div_eq_zero_iff] at hk
          exact hk.resolve_right hδ
        have hvq : (v : ℚ) ≠ 0 := by exact_mod_cast hv
        have hlin_q : (a : ℚ) * (v - p * u) + b * u = 0 := by
          have := congrArg (· * (v : ℚ)) hval0
          field_simp [hvq] at this
          linarith
        have hlin : a * (v - p * u) + b * u = 0 := by exact_mod_cast hlin_q
        have hu_prev : A (n₀ - 1) = v - p * u := by
          have hrec := secondOrderBiSeq_add_two p r s (n₀ - 1)
          have e1 : n₀ - 1 + 1 = n₀ := by ring
          have e2 : n₀ - 1 + 2 = n₀ + 1 := by ring
          rw [e1, e2] at hrec
          linarith
        have hprev_eq : a * A (n₀ - 1) = -b * u := by
          have : a * (v - p * u) + b * u = 0 := hlin
          rw [← hu_prev] at this
          linarith
        have hcop_prev : Int.gcd (A (n₀ - 1)) u = 1 := by
          have := secondOrderBiSeq_gcd p r s hrs (n₀ - 1)
          simpa [u, show n₀ - 1 + 1 = n₀ by ring] using this
        have hcop_is : IsCoprime (A (n₀ - 1)) u := Int.isCoprime_iff_gcd_eq_one.mpr hcop_prev
        have hdvd_b : A (n₀ - 1) ∣ -b := hcop_is.dvd_of_dvd_mul_right ⟨a, by linarith⟩
        obtain ⟨c, hc⟩ := hdvd_b
        have hc0 : c ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hc
          have hb0 : b = 0 := by omega
          have ha0 : a = 0 := by
            rw [hb0, neg_zero, zero_mul] at hprev_eq
            exact (mul_eq_zero.mp hprev_eq).resolve_right (hzero (n₀ - 1))
          exact hab (Prod.ext ha0 hb0)
        have ha_eq : a = c * u := by
          have h1 : A (n₀ - 1) * a = A (n₀ - 1) * (c * u) := by
            calc
              A (n₀ - 1) * a = a * A (n₀ - 1) := mul_comm _ _
              _ = -b * u := hprev_eq
              _ = (A (n₀ - 1) * c) * u := by rw [hc]
              _ = A (n₀ - 1) * (c * u) := mul_assoc _ _ _
          exact mul_left_cancel₀ (hzero (n₀ - 1)) h1
        have hb_eq : -b = c * A (n₀ - 1) := by linarith
        have hseq : ∀ t : ℤ, secondOrderBiSeq p (-b) a t = c * A (n₀ - 1 + t) := by
          intro t
          rw [hb_eq, ha_eq, secondOrderBiSeq_scale]
          congr 1
          have hsh := secondOrderBiSeq_shift p r s (n₀ - 1) t
          simpa [u, show n₀ - 1 + 1 = n₀ by ring] using hsh
        refine ⟨1 - n₀, ?_, ?_⟩
        · have h1 := hseq (1 - n₀ + 1)
          have e1 : n₀ - 1 + (1 - n₀ + 1) = 1 := by ring
          rw [e1] at h1
          rw [h1]
          exact mul_ne_zero hc0 (by simpa [A, secondOrderBiSeq, secondOrderFwd] using hs)
        · have h0 := hseq (1 - n₀)
          have h1 := hseq (1 - n₀ + 1)
          have e0 : n₀ - 1 + (1 - n₀) = 0 := by ring
          have e1 : n₀ - 1 + (1 - n₀ + 1) = 1 := by ring
          rw [e0] at h0; rw [e1] at h1
          have h0q : (secondOrderBiSeq p (-b) a (1 - n₀) : ℚ) = (c : ℚ) * r := by
            exact_mod_cast (by simpa [A, secondOrderBiSeq, secondOrderFwd] using h0)
          have h1q : (secondOrderBiSeq p (-b) a (1 - n₀ + 1) : ℚ) = (c : ℚ) * s := by
            exact_mod_cast (by simpa [A, secondOrderBiSeq, secondOrderFwd] using h1)
          have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
          rw [hx_eq, h0q, h1q, mul_div_mul_left _ _ hcq]
      · right; right
        have hMsq := mValue_sq_eq hp hv hk
        obtain ⟨M, hM_eq⟩ := exists_intCast_eq_of_sq_eq_aux hMsq
        have hk_next := secondOrderGenValue_family_integer a b p hp r s hs hrs hint (n₀ + 1)
          (by simpa [show n₀ + 1 + 1 = n₀ + 2 by ring] using hw)
        obtain ⟨k', hk'⟩ := hk_next
        have hNsq := mValue_sq_eq hp hw (by simpa [show n₀ + 1 + 1 = n₀ + 2 by ring] using hk')
        obtain ⟨N, hN_eq⟩ := exists_intCast_eq_of_sq_eq_aux hNsq
        have hrel :=
          (secondOrderMValue_relations a b p hp u v (fun h => hv (congrArg Prod.snd h))).2
        have hw_eq : u + p * v = w := by
          have := secondOrderBiSeq_add_two p r s n₀
          linarith
        rw [hw_eq, hM_eq, hN_eq] at hrel
        have hMN : M ^ 2 + (p ^ 2 + 2) * M * N + N ^ 2 =
            a * b * p ^ 3 + (a ^ 2 - b ^ 2) * p ^ 2 := by
          exact_mod_cast hrel
        have hM_sq_int : M ^ 2 = (k * p - a * p + b) ^ 2 - 4 * k * (a - k) := by
          rw [hM_eq] at hMsq
          exact_mod_cast hMsq
        have hM_bound : (M : ℝ) ^ 2 ≤
            if 0 ≤ a * b * p ^ 3 + (a ^ 2 - b ^ 2) * p ^ 2 then
              ((a * b * p ^ 3 + (a ^ 2 - b ^ 2) * p ^ 2 : ℤ) : ℝ) / (p ^ 2 + 4)
            else ((-a * b * p + b ^ 2 - a ^ 2 : ℤ) : ℝ) := by
          have hMR : (secondOrderMValue a b p u v : ℝ) = (M : ℝ) := by
            rw [hM_eq]; norm_cast
          simpa [u, v, hMR] using hn₀
        refine ⟨M, N, k, hM_bound, hMN, hk0, hM_sq_int, (u : ℚ) / v, ?_, ?_⟩
        · have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
          have hδ := one_sub_mul_sub_sq_ne_zero hp ((u : ℚ) / v)
          unfold secondOrderGenValue at hk
          rw [div_eq_iff hδ] at hk
          have hquad : (2 * (k : ℚ) * ((u : ℚ) / v) - (a * p - k * p - b)) ^ 2 = (M : ℚ) ^ 2 := by
            have hMq : (M : ℚ) ^ 2 = ((k : ℚ) * p - a * p + b) ^ 2 - 4 * k * (a - k) := by
              exact_mod_cast hM_sq_int
            rw [hMq]
            linear_combination 4 * (k : ℚ) * hk
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hquad with hpos | hneg
          · left
            have h2k : (2 : ℚ) * k ≠ 0 := mul_ne_zero (by norm_num) hkq
            rw [eq_div_iff h2k]
            linarith
          · right
            have h2k : (2 : ℚ) * k ≠ 0 := mul_ne_zero (by norm_num) hkq
            rw [eq_div_iff h2k]
            linarith
        · rw [hx_eq]
          exact isInSecondOrderFamily_of_shift hs hrs n₀ hv

private theorem secondOrderBiSeq_zero_one_ne_zero {p : ℤ} (hp : p ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    secondOrderBiSeq p 0 1 n ≠ 0 := by
  -- Use `secondOrderBiSeq_neg_zero_one` symmetry or monotonicity of `|U_k|` for `k ≥ 1`.
  have hfwd : ∀ k : ℕ, 1 ≤ k → (secondOrderFwd p 0 1 k).natAbs ≥ 1 ∧
      (secondOrderFwd p 0 1 (k + 1)).natAbs ≥ (secondOrderFwd p 0 1 k).natAbs := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        refine ⟨by simp [secondOrderFwd], ?_⟩
        simp only [secondOrderFwd, mul_one, add_zero]
        exact Int.natAbs_pos.mpr hp
      | succ m =>
        obtain ⟨h1, h2⟩ := ih (by omega)
        refine ⟨le_trans h1 h2, ?_⟩
        change (p * secondOrderFwd p 0 1 (m + 2) + secondOrderFwd p 0 1 (m + 1)).natAbs ≥
          (secondOrderFwd p 0 1 (m + 2)).natAbs
        have hp1 : 1 ≤ p.natAbs := Int.natAbs_pos.mpr hp
        have hmul : (p * secondOrderFwd p 0 1 (m + 2)).natAbs =
            p.natAbs * (secondOrderFwd p 0 1 (m + 2)).natAbs := Int.natAbs_mul _ _
        by_cases hp2 : 2 ≤ p.natAbs
        · have hge : (p * secondOrderFwd p 0 1 (m + 2)).natAbs ≥
              (secondOrderFwd p 0 1 (m + 2)).natAbs + (secondOrderFwd p 0 1 (m + 1)).natAbs := by
            rw [hmul]; nlinarith
          have htri := Int.natAbs_sub_le (p * secondOrderFwd p 0 1 (m + 2) +
            secondOrderFwd p 0 1 (m + 1)) (secondOrderFwd p 0 1 (m + 1))
          simp only [add_sub_cancel_right] at htri
          omega
        · -- `p = 1` or `p = -1`: Fibonacci up to alternating signs!
          have hp_pm : p = 1 ∨ p = -1 := by
            have : p.natAbs = 1 := by omega
            exact Int.natAbs_eq_iff.mp this
          rcases hp_pm with rfl | rfl
          · have hpos : ∀ t : ℕ, 1 ≤ t → 0 < secondOrderFwd 1 0 1 t := by
              intro t ht
              induction t using Nat.strong_induction_on with
              | ind t iht =>
                match t with
                | 0 => omega
                | 1 => simp [secondOrderFwd]
                | 2 => simp [secondOrderFwd]
                | t + 3 =>
                  have := iht (t + 2) (by omega) (by omega)
                  have := iht (t + 1) (by omega) (by omega)
                  change 0 < 1 * secondOrderFwd 1 0 1 (t + 2) + secondOrderFwd 1 0 1 (t + 1)
                  omega
            have ha := hpos (m + 2) (by omega)
            have hb := hpos (m + 1) (by omega)
            have hsum : 1 * secondOrderFwd 1 0 1 (m + 2) + secondOrderFwd 1 0 1 (m + 1) ≥
                secondOrderFwd 1 0 1 (m + 2) := by omega
            omega
          · have hsign : ∀ t : ℕ, 1 ≤ t →
                0 < (-1 : ℤ) ^ (t + 1) * secondOrderFwd (-1) 0 1 t := by
              intro t ht
              induction t using Nat.strong_induction_on with
              | ind t iht =>
                match t with
                | 0 => omega
                | 1 => simp [secondOrderFwd]
                | 2 => simp [secondOrderFwd]
                | t + 3 =>
                  have ha := iht (t + 2) (by omega) (by omega)
                  have hb := iht (t + 1) (by omega) (by omega)
                  have hrec : secondOrderFwd (-1) 0 1 (t + 3) =
                      -secondOrderFwd (-1) 0 1 (t + 2) + secondOrderFwd (-1) 0 1 (t + 1) := by
                    change (-1) * secondOrderFwd (-1) 0 1 (t + 2) +
                      secondOrderFwd (-1) 0 1 (t + 1) = _
                    ring
                  rw [hrec]
                  have he1 : (-1 : ℤ) ^ (t + 3 + 1) * (-secondOrderFwd (-1) 0 1 (t + 2)) =
                      (-1 : ℤ) ^ (t + 2 + 1) * secondOrderFwd (-1) 0 1 (t + 2) := by
                    rw [show t + 3 + 1 = (t + 2 + 1) + 1 by omega, pow_succ]
                    ring
                  have he2 : (-1 : ℤ) ^ (t + 3 + 1) * secondOrderFwd (-1) 0 1 (t + 1) =
                      (-1 : ℤ) ^ (t + 1 + 1) * secondOrderFwd (-1) 0 1 (t + 1) := by
                    rw [show t + 3 + 1 = (t + 1 + 1) + 2 by omega, pow_add]
                    ring
                  rw [mul_add, he1, he2]
                  omega
            have ha := hsign (m + 2) (by omega)
            have hb := hsign (m + 1) (by omega)
            have hrec : (-1) * secondOrderFwd (-1) 0 1 (m + 2) +
                secondOrderFwd (-1) 0 1 (m + 1) =
                (-1 : ℤ) ^ (m + 4) * ((-1 : ℤ) ^ (m + 3) * secondOrderFwd (-1) 0 1 (m + 2) +
                  (-1 : ℤ) ^ (m + 2) * secondOrderFwd (-1) 0 1 (m + 1)) := by
              have hsq : ((-1 : ℤ) ^ (m + 2)) ^ 2 = 1 := by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num
              rw [show m + 4 = (m + 2) + 2 by omega, show m + 3 = (m + 2) + 1 by omega,
                pow_add, pow_succ]
              linear_combination ((-1) * secondOrderFwd (-1) 0 1 (m + 2) +
                secondOrderFwd (-1) 0 1 (m + 1)) * hsq.symm
            rw [hrec, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
              one_mul]
            have h1' : (secondOrderFwd (-1) 0 1 (m + 2)).natAbs =
                ((-1 : ℤ) ^ (m + 3) * secondOrderFwd (-1) 0 1 (m + 2)).natAbs := by
              rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
            rw [h1']
            set X : ℤ := (-1 : ℤ) ^ (m + 3) * secondOrderFwd (-1) 0 1 (m + 2)
            set Y : ℤ := (-1 : ℤ) ^ (m + 2) * secondOrderFwd (-1) 0 1 (m + 1)
            have hX : 0 < X := ha
            have hY : 0 < Y := hb
            omega
  have hsymm : ∀ k : ℕ, secondOrderBiSeq p 0 1 (-(k : ℤ)) =
      (-1 : ℤ) ^ (k + 1) * secondOrderBiSeq p 0 1 k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => simp [secondOrderBiSeq, secondOrderFwd]
      | 1 =>
        have := (secondOrderBiSeq_small p 0 1).2.2.2
        simp only [mul_zero, sub_zero] at this
        simpa [secondOrderBiSeq, secondOrderFwd] using this
      | k + 2 =>
        have hk0 := ih k (by omega)
        have hk1 := ih (k + 1) (by omega)
        have hL := secondOrderBiSeq_add_two p 0 1 (-((k + 2 : ℕ) : ℤ))
        have hR := secondOrderBiSeq_add_two p 0 1 k
        have e1 : -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by omega
        have e2 : -((k + 2 : ℕ) : ℤ) + 2 = -(k : ℤ) := by omega
        rw [e1, e2, hk0, hk1] at hL
        have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
        have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
        rw [hcast, hcast1] at hL
        rw [hcast, hR]
        simp only [pow_succ] at hL ⊢
        linarith
  rcases n with k | k
  · have hk : 1 ≤ k := by
      have : k ≠ 0 := by intro h; subst h; exact hn rfl
      omega
    have hge := (hfwd k hk).1
    intro h0
    have : (secondOrderFwd p 0 1 k).natAbs = 0 := by
      simpa [secondOrderBiSeq] using congrArg Int.natAbs h0
    omega
  · have hEq : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
    rw [hEq, hsymm (k + 1)]
    have hge := (hfwd (k + 1) (by omega)).1
    intro h0
    have hpos : secondOrderBiSeq p 0 1 ((k + 1 : ℕ) : ℤ) ≠ 0 := by
      intro hz
      have : (secondOrderFwd p 0 1 (k + 1)).natAbs = 0 := by
        simpa [secondOrderBiSeq] using congrArg Int.natAbs hz
      omega
    have hp1 : (-1 : ℤ) ^ (k + 1 + 1) ≠ 0 := pow_ne_zero _ (by decide)
    exact mul_ne_zero hp1 hpos h0

/-- **Rationals where $x/(1 - px - x^2)$ is an integer.** Let $p \ne 0$ be an integer, let
$G(x) = \frac{x}{1 - px - x^2}$ for rational $x$, and let $A^{(0,1)}$ be the two-sided integer
sequence with $A^{(0,1)}_0 = 0$, $A^{(0,1)}_1 = 1$ and
$A^{(0,1)}_{n+2} = pA^{(0,1)}_{n+1} + A^{(0,1)}_n$ for all integers $n$. Then the set of rational
numbers $x$ for which $G(x)$ is an integer is
$\{A^{(0,1)}_n / A^{(0,1)}_{n+1} : n \in \mathbb{Z},\ n \ne -1\}$.

Source: Luu Ba Thang and Nguyen Duy Nguyen, *Integer Values of Generating Functions for a Type of
Second-Order Linear Recurrence Sequence*, Journal of Integer Sequences 28 (2025),
Article 25.8.3, Corollary 13 (`jis-2025-25.8.3-cor-13`). -/
public theorem secondOrderGenValue_zero_one_integer_set (p : ℤ) (hp : p ≠ 0) :
    {x : ℚ | ∃ z : ℤ, secondOrderGenValue 0 1 p x = z} =
      {x | ∃ n : ℤ, n ≠ -1 ∧
        x = (secondOrderBiSeq p 0 1 n : ℚ) / secondOrderBiSeq p 0 1 (n + 1)} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    have halg := (secondOrderGenValue_algorithm 0 1 p hp (by decide)).2 x hx
    rcases halg with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨M, N, k, hB, _, hk0, hMsq, _⟩
    · refine ⟨n, ?_, rfl⟩
      intro hneg1; subst hneg1
      exact hn (by simp [secondOrderBiSeq, secondOrderFwd])
    · -- `A^{(-1, 0)}_m = -A^{(0, 1)}_{m - 1}`
      have hrel : ∀ m : ℤ, secondOrderBiSeq p (-1) 0 m = -secondOrderBiSeq p 0 1 (m - 1) := by
        intro m
        have hsh := secondOrderBiSeq_shift p 0 1 (-1) m
        have hsc := secondOrderBiSeq_scale p (-1) 1 0 m
        have hsmall := secondOrderBiSeq_small p 0 1
        have hm1 : secondOrderBiSeq p 0 1 (-1) = 1 := by
          simpa using hsmall.2.2.2
        have h0 : secondOrderBiSeq p 0 1 (-1 + 1) = 0 := by
          simp [hsmall.1]
        rw [hm1, h0] at hsh
        have hsc' : secondOrderBiSeq p (-1) 0 m = (-1) * secondOrderBiSeq p 1 0 m := by
          simpa using hsc
        rw [hsc', hsh]
        have hsub : -1 + m = m - 1 := by omega
        rw [hsub]
        ring
      refine ⟨n - 1, ?_, ?_⟩
      · intro h0
        have hn0 : n = 0 := by omega
        subst hn0
        exact hn (by simp [secondOrderBiSeq, secondOrderFwd])
      · rw [hrel n, hrel (n + 1), add_sub_cancel_right]
        push_cast
        rw [neg_div_neg_eq, sub_add_cancel]
    · -- `E = -p^2 < 0`, so `M^2 ≤ 1`, contradicting `M^2 = (kp + 1)^2 + 4k^2 ≥ 4`.
      have hE_neg : ¬ (0 : ℤ) ≤ 0 * 1 * p ^ 3 + (0 ^ 2 - 1 ^ 2) * p ^ 2 := by
        have : 0 < p ^ 2 := sq_pos_of_ne_zero hp
        linarith
      simp only [hE_neg, ↓reduceIte] at hB
      have hB' : M ^ 2 ≤ 1 := by
        have : (M : ℝ) ^ 2 ≤ (1 : ℝ) := by simpa using hB
        exact_mod_cast this
      have hk1 : 1 ≤ k ^ 2 := by
        have : 0 < k ^ 2 := sq_pos_of_ne_zero hk0
        omega
      nlinarith [sq_nonneg (k * p + 1)]
  · rintro ⟨n, hn, rfl⟩
    exact (secondOrderGenValue_trivial_families_integer 0 1 p hp).1 n hn

private theorem secondOrderBiSeq_zero_one_eq_lucasU (p : ℤ) (n : ℕ) :
    secondOrderBiSeq p 0 1 n = lucasU ⟨p, -1, by norm_num⟩ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [secondOrderBiSeq, secondOrderFwd, lucasU]
    | 1 => simp [secondOrderBiSeq, secondOrderFwd, lucasU]
    | n + 2 =>
      have h0 := ih n (by omega)
      have h1 := ih (n + 1) (by omega)
      have hL : secondOrderBiSeq p 0 1 ((n + 2 : ℕ) : ℤ) =
          p * secondOrderBiSeq p 0 1 ((n + 1 : ℕ) : ℤ) + secondOrderBiSeq p 0 1 n := by
        have := secondOrderBiSeq_add_two p 0 1 n
        have hc1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
        have hc2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by omega
        rw [hc1, hc2]
        exact this
      have hR : lucasU ⟨p, -1, by norm_num⟩ (n + 2) =
          p * lucasU ⟨p, -1, by norm_num⟩ (n + 1) - (-1) * lucasU ⟨p, -1, by norm_num⟩ n := by
        simp [lucasU]
      rw [hL, hR, h0, h1]
      ring

/-- **Integer values of $x/(1 - px - x^2)$ come from Lucas ratios.** Let $p \ne 0$ be an integer,
let $(U_n)_{n \ge 0}$ be the Lucas sequence $U(p, -1)$, so $U_0 = 0$, $U_1 = 1$ and
$U_{n+2} = pU_{n+1} + U_n$, and let $G(x) = \frac{x}{1 - px - x^2}$ for rational $x$. Then
$G(U_n/U_{n+1})$ is an integer for every natural number $n$; and if $G(x) = k$ for a rational
number $x$ and an integer $k$, then $G(U_n/U_{n+1}) = k$ for some natural number $n$.

Source: Luu Ba Thang and Nguyen Duy Nguyen, *Integer Values of Generating Functions for a Type of
Second-Order Linear Recurrence Sequence*, Journal of Integer Sequences 28 (2025),
Article 25.8.3, Corollary 14 (`jis-2025-25.8.3-cor-14`). -/
public theorem secondOrderGenValue_lucasU (p : ℤ) (hp : p ≠ 0) :
    (∀ n : ℕ, ∃ z : ℤ, secondOrderGenValue 0 1 p
      ((lucasU ⟨p, -1, by norm_num⟩ n : ℚ) / lucasU ⟨p, -1, by norm_num⟩ (n + 1)) = z) ∧
    ∀ (x : ℚ) (k : ℤ), secondOrderGenValue 0 1 p x = k → ∃ n : ℕ, secondOrderGenValue 0 1 p
      ((lucasU ⟨p, -1, by norm_num⟩ n : ℚ) / lucasU ⟨p, -1, by norm_num⟩ (n + 1)) = k := by
  have hU (n : ℕ) : (lucasU ⟨p, -1, by norm_num⟩ n : ℚ) = secondOrderBiSeq p 0 1 n := by
    exact_mod_cast (secondOrderBiSeq_zero_one_eq_lucasU p n).symm
  constructor
  · intro n
    rw [hU n, hU (n + 1)]
    exact (secondOrderGenValue_trivial_families_integer 0 1 p hp).1 n (by omega)
  · intro x k hk
    have hmem : x ∈ {y : ℚ | ∃ z : ℤ, secondOrderGenValue 0 1 p y = z} := ⟨k, hk⟩
    rw [secondOrderGenValue_zero_one_integer_set p hp] at hmem
    obtain ⟨m, hm, rfl⟩ := hmem
    rcases m with n | n
    · refine ⟨n, ?_⟩
      rw [hU n, hU (n + 1)]
      simpa using hk
    · -- `m = -(n + 1)` with `m ≠ -1`, so `n ≥ 1`. Then `G(A_{-n-1} / A_{-n}) = G(A_n / A_{n+1})`.
      have hn1 : 1 ≤ n := by
        by_contra h0
        have : n = 0 := by omega
        subst this
        exact hm rfl
      have hsymm : ∀ t : ℕ, secondOrderBiSeq p 0 1 (-(t : ℤ)) =
          (-1 : ℤ) ^ (t + 1) * secondOrderBiSeq p 0 1 t := by
        intro t
        induction t using Nat.strong_induction_on with
        | ind t ih =>
          match t with
          | 0 => simp [secondOrderBiSeq, secondOrderFwd]
          | 1 =>
            have := (secondOrderBiSeq_small p 0 1).2.2.2
            simp only [mul_zero, sub_zero] at this
            simpa [secondOrderBiSeq, secondOrderFwd] using this
          | t + 2 =>
            have ht0 := ih t (by omega)
            have ht1 := ih (t + 1) (by omega)
            have hL := secondOrderBiSeq_add_two p 0 1 (-((t + 2 : ℕ) : ℤ))
            have hR := secondOrderBiSeq_add_two p 0 1 t
            have e1 : -((t + 2 : ℕ) : ℤ) + 1 = -((t + 1 : ℕ) : ℤ) := by omega
            have e2 : -((t + 2 : ℕ) : ℤ) + 2 = -(t : ℤ) := by omega
            rw [e1, e2, ht0, ht1] at hL
            have hcast : ((t + 2 : ℕ) : ℤ) = (t : ℤ) + 2 := by omega
            have hcast1 : ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 := by omega
            rw [hcast, hcast1] at hL
            rw [hcast, hR]
            simp only [pow_succ] at hL ⊢
            linarith
      refine ⟨n, ?_⟩
      rw [hU n, hU (n + 1)]
      rw [← hk]
      have hEq1 : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
      have hEq2 : Int.negSucc n + 1 = -(n : ℤ) := by omega
      rw [hEq2, hEq1, hsymm (n + 1), hsymm n]
      have hAn : secondOrderBiSeq p 0 1 n ≠ 0 :=
        secondOrderBiSeq_zero_one_ne_zero hp (by omega)
      have hAn1 : secondOrderBiSeq p 0 1 ((n + 1 : ℕ) : ℤ) ≠ 0 :=
        secondOrderBiSeq_zero_one_ne_zero hp (by omega)
      have hAnq : (secondOrderBiSeq p 0 1 n : ℚ) ≠ 0 := by exact_mod_cast hAn
      have hAn1q : (secondOrderBiSeq p 0 1 ((n + 1 : ℕ) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hAn1
      have hneg_ratio :
          (((-1 : ℤ) ^ (n + 1 + 1) * secondOrderBiSeq p 0 1 ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) /
              (((-1 : ℤ) ^ (n + 1) * secondOrderBiSeq p 0 1 n : ℤ) : ℚ) =
            -(secondOrderBiSeq p 0 1 ((n + 1 : ℕ) : ℤ) : ℚ) / secondOrderBiSeq p 0 1 n := by
        push_cast
        rw [pow_succ]
        have hsgn : ((-1 : ℚ) ^ (n + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [hsgn, hAnq]
      rw [hneg_ratio]
      unfold secondOrderGenValue
      have hδ1 := one_sub_mul_sub_sq_ne_zero hp
        ((secondOrderBiSeq p 0 1 n : ℚ) / secondOrderBiSeq p 0 1 ((n + 1 : ℕ) : ℤ))
      have hδ2 := one_sub_mul_sub_sq_ne_zero hp
        (-(secondOrderBiSeq p 0 1 ((n + 1 : ℕ) : ℤ) : ℚ) / secondOrderBiSeq p 0 1 n)
      rw [div_eq_div_iff hδ1 hδ2]
      field_simp [hAnq, hAn1q]
      ring

/-- **Integer values of $(1 - px + x)/(1 - px - x^2)$.** Let $p \ne 0$ be an integer, let
$A(x) = \frac{1 - px + x}{1 - px - x^2}$ for rational $x$, and for integers $r, s$ let $A^{(r,s)}$
be the two-sided integer sequence with $A^{(r,s)}_0 = r$, $A^{(r,s)}_1 = s$ and
$A^{(r,s)}_{n+2} = pA^{(r,s)}_{n+1} + A^{(r,s)}_n$ for all integers $n$. If $x$ is a rational
number for which $A(x)$ is an integer, then there is an integer $n$ with $A^{(0,1)}_{n+1} \ne 0$
and $x = A^{(0,1)}_n / A^{(0,1)}_{n+1}$, or there is an integer $n$ with $A^{(-1,1)}_{n+1} \ne 0$
and $x = A^{(-1,1)}_n / A^{(-1,1)}_{n+1}$.

Source: Luu Ba Thang and Nguyen Duy Nguyen, *Integer Values of Generating Functions for a Type of
Second-Order Linear Recurrence Sequence*, Journal of Integer Sequences 28 (2025),
Article 25.8.3, Corollary 15 (`jis-2025-25.8.3-cor-15`). -/
public theorem secondOrderGenValue_one_one_families (p : ℤ) (hp : p ≠ 0) (x : ℚ)
    (hx : ∃ z : ℤ, secondOrderGenValue 1 1 p x = z) :
    (∃ n : ℤ, secondOrderBiSeq p 0 1 (n + 1) ≠ 0 ∧
      x = (secondOrderBiSeq p 0 1 n : ℚ) / secondOrderBiSeq p 0 1 (n + 1)) ∨
    ∃ n : ℤ, secondOrderBiSeq p (-1) 1 (n + 1) ≠ 0 ∧
      x = (secondOrderBiSeq p (-1) 1 n : ℚ) / secondOrderBiSeq p (-1) 1 (n + 1) := by
  have halg := (secondOrderGenValue_algorithm 1 1 p hp (by decide)).2 x hx
  rcases halg with h1 | h2 | ⟨M, N, k, hB, _, hk0, hMsq, x', hx', hfam⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · have hM_le_abs : (M : ℝ) ^ 2 ≤ |(p : ℝ)| := by
      by_cases hp0 : 0 ≤ p
      · have hE : (0 : ℤ) ≤ 1 * 1 * p ^ 3 + (1 ^ 2 - 1 ^ 2) * p ^ 2 := by
          have : 0 ≤ p ^ 3 := pow_nonneg hp0 3
          linarith
        simp only [hE, ↓reduceIte] at hB
        have hpR : (0 : ℝ) ≤ p := by exact_mod_cast hp0
        rw [abs_of_nonneg hpR]
        refine hB.trans ?_
        have hden : (0 : ℝ) < (p : ℝ) ^ 2 + 4 := by positivity
        rw [div_le_iff₀ hden]
        push_cast
        nlinarith
      · have hpneg : p < 0 := by omega
        have hE : ¬ (0 : ℤ) ≤ 1 * 1 * p ^ 3 + (1 ^ 2 - 1 ^ 2) * p ^ 2 := by
          have : p ^ 3 < 0 := by nlinarith [sq_pos_of_ne_zero hp]
          linarith
        simp only [hE, ↓reduceIte] at hB
        have hpR : (p : ℝ) < 0 := by exact_mod_cast hpneg
        rw [abs_of_neg hpR]
        have : ((-1 * 1 * p + 1 ^ 2 - 1 ^ 2 : ℤ) : ℝ) = -(p : ℝ) := by
          push_cast; ring
        linarith
    by_cases hk1 : k = 1
    · subst hk1
      have hM1 : M ^ 2 = 1 := by linarith
      have hMpm : M = 1 ∨ M = -1 := by
        have h1 : (M.natAbs : ℤ) ^ 2 = 1 := by simpa only [Int.natAbs_sq] using hM1
        have h2 : M.natAbs ^ 2 = 1 := by exact_mod_cast h1
        have h3 : M.natAbs = 1 :=
          Nat.eq_one_of_mul_eq_one_left (by simpa only [sq] using h2)
        exact Int.natAbs_eq_iff.mp h3
      have hx'_cases : x' = 0 ∨ x' = -1 := by
        rcases hx' with rfl | rfl <;> rcases hMpm with rfl | rfl <;> norm_num
      rcases hx'_cases with rfl | rfl
      · left
        simpa [IsInSecondOrderFamily] using hfam
      · right
        simpa [IsInSecondOrderFamily] using hfam
    · exfalso
      have hk_prod : 2 ≤ k * (k - 1) := by
        rcases lt_or_gt_of_ne hk0 with hlt | hgt
        · nlinarith
        · have : 2 ≤ k := by omega
          nlinarith
      have hkm1 : 1 ≤ (k - 1) ^ 2 := by
        have : k - 1 ≠ 0 := by omega
        nlinarith
      have hM_int : M ^ 2 = ((k - 1) * p + 1) ^ 2 + 4 * (k * (k - 1)) := by linarith
      have hsq_lb : (|p| - 1) ^ 2 ≤ ((k - 1) * p + 1) ^ 2 := by
        have h1 : |p| ≤ |(k - 1) * p| := by
          rw [abs_mul]
          have : 1 ≤ |k - 1| := by
            have : k - 1 ≠ 0 := by omega
            exact Int.one_le_abs this
          nlinarith [abs_nonneg p]
        have h2 : |(k - 1) * p| - 1 ≤ |(k - 1) * p + 1| := by
          have := abs_add_le ((k - 1) * p + 1) (-1)
          simp only [add_neg_cancel_right, abs_neg, abs_one] at this
          linarith
        have h3 : 0 ≤ |p| - 1 := by
          have : 1 ≤ |p| := Int.one_le_abs hp
          linarith
        have h4 : |p| - 1 ≤ |(k - 1) * p + 1| := by linarith
        have h5 := mul_self_le_mul_self h3 h4
        simpa only [sq, abs_mul_abs_self] using h5
      have hM_gt : |p| < M ^ 2 := by
        nlinarith [sq_nonneg (|p| - 2)]
      have hM_gtR : |(p : ℝ)| < (M : ℝ) ^ 2 := by exact_mod_cast hM_gt
      linarith

end

end MetaMathlibExt
