/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.ArithmeticFunction.UnitaryConvolution
public import MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentities
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Horadam, arithmetic-function, and convolution identities for (a, b)-Fibonacci numbers

Proves the remaining four statements from Emil Daniel Schwab, "Fibonacci Numbers via Dirichlet
Convolution and Lucas Numbers via Unitary Convolution", *Journal of Integer Sequences* 28 (2025),
Article 25.1.7 (<https://cs.uwaterloo.ca/journals/JIS/VOL28/Schwab/schwab3.html>):

* `horadamAB_neg_pow_zero` (Lemma 6): expresses `H_{m+1}^{a,b}((-b)^n, 0)` as
  `(-1)^n b^{n+1} F_m^{a,b}` for all `m : ℕ`, and gives the `m = 0` value when `b ≠ 0`.
* `fibLucas_arithmeticFunction_identities` (Theorem 3): prime-power evaluations and Dirichlet and
  unitary convolution identities relating `α^Ω ∗ β^Ω`, `α^Ω ⊔ β^Ω`, `γ^Ω ∗ (-γ)^Ω`, and the
  multiplicative functions associated to `H_m^{a,b}(1, 0)` and `μ_a`.
* `sum_lucasAB_mul_fibAB` (Theorem 13): closed form for
  `∑ i ∈ Finset.Icc 1 n, L_{n-i}^{a,b} F_i^{c,d}` in terms of the roots `α, β` of `x^2 - ax - b`
  when neither root satisfies `x^2 - cx - d = 0`.
* `disc_mul_sum_fibAB_mul_fibAB` (Theorem 15, Szakács):
  `(a^2 + 4b) ∑ i ∈ Finset.range (n + 1), F_i^{a,b} F_{n-i}^{a,b}` equals
  `(n + 1) L_n^{a,b} - 2 F_{n+1}^{a,b}` for all `a, b : ℂ` and `n : ℕ`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesWanted

open ArithmeticFunction MetaMathlibExt

private theorem root_pow_add_two {a b x : ℂ} (hx : x ^ 2 = a * x + b) (m : ℕ) :
    x ^ (m + 2) = a * x ^ (m + 1) + b * x ^ m := by
  calc
    x ^ (m + 2) = x ^ 2 * x ^ m := by ring
    _ = (a * x + b) * x ^ m := by rw [hx]
    _ = a * x ^ (m + 1) + b * x ^ m := by ring

private theorem root_pow_add_eq_lucasAB {a b α β : ℂ} (hsum : α + β = a) (hprod : α * β = -b)
    (m : ℕ) : α ^ m + β ^ m = lucasAB a b m := by
  have hα : α ^ 2 = a * α + b := by linear_combination α * hsum - hprod
  have hβ : β ^ 2 = a * β + b := by linear_combination β * hsum - hprod
  induction m using Nat.twoStepInduction with
  | zero => simp [lucasAB]; ring
  | one => simp [lucasAB, hsum]
  | more k ih₀ ih₁ =>
    rw [root_pow_add_two hα k, root_pow_add_two hβ k, lucasAB_add_two]
    linear_combination a * ih₁ + b * ih₀

private theorem sum_root_pow_mul_eq_fibAB_succ {a b α β : ℂ} (hsum : α + β = a)
    (hprod : α * β = -b) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), α ^ k * β ^ (m - k) = fibAB a b (m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [fibAB]
  | one =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [fibAB, add_comm, hsum]
  | more k ih₀ ih₁ =>
    have hstep :
        ∑ i ∈ Finset.range (k + 2 + 1), α ^ i * β ^ (k + 2 - i) =
          (α + β) * (∑ i ∈ Finset.range (k + 1 + 1), α ^ i * β ^ (k + 1 - i)) -
            α * β * (∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i)) := by
      have hαsum :
          α * (∑ i ∈ Finset.range (k + 1 + 1), α ^ i * β ^ (k + 1 - i)) =
            ∑ i ∈ Finset.range (k + 2), α ^ (i + 1) * β ^ (k + 2 - (i + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.succ_sub_succ_eq_sub, pow_succ']
        ring
      have hβsum :
          β * (∑ i ∈ Finset.range (k + 1 + 1), α ^ i * β ^ (k + 1 - i)) =
            β ^ (k + 2) +
              α * β * (∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i)) := by
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, Finset.mul_sum]
        simp only [Nat.sub_zero, pow_zero, one_mul]
        rw [show β * β ^ (k + 1) = β ^ (k + 2) by ring, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.succ_sub_succ_eq_sub, pow_succ']
        ring
      rw [Finset.sum_range_succ', add_mul, hαsum, hβsum]
      simp only [Nat.sub_zero, pow_zero, one_mul]
      ring
    rw [hstep, hsum, hprod, ih₁, ih₀, fibAB_add_two a b (k + 1)]
    ring

private theorem lucasAB_succ_eq_fibAB_add_b_mul_fibAB (a b : ℂ) (k : ℕ) :
    lucasAB a b (k + 1) = fibAB a b (k + 2) + b * fibAB a b k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lucasAB, fibAB]
  | one => simp [lucasAB, fibAB]; ring
  | more k ih₀ ih₁ =>
    rw [lucasAB_add_two a b (k + 1), ih₁, ih₀, fibAB_add_two a b (k + 2), fibAB_add_two a b k]
    ring

private theorem mul_apply_prime_pow (f g : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (f * g) (p ^ m) = ∑ k ∈ Finset.range (m + 1), f (p ^ k) * g (p ^ (m - k)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun a b => f a * g b),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Function.Embedding.coeFn_mk, Nat.pow_div hkm hp.pos]

private theorem sum_pow_mul_fibAB (c d x : ℂ) (hx : x ^ 2 - c * x - d ≠ 0) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, x ^ (n - i) * fibAB c d i =
      (x ^ (n + 1) - x * fibAB c d (n + 1) - d * fibAB c d n) / (x ^ 2 - c * x - d) := by
  apply (eq_div_iff hx).2
  induction n with
  | zero =>
    rw [show Finset.Icc 1 (0 : ℕ) = ∅ from by decide, Finset.sum_empty, zero_mul]
    simp [fibAB]
  | succ n ih =>
    have hsum :
        ∑ i ∈ Finset.Icc 1 (n + 1), x ^ (n + 1 - i) * fibAB c d i =
          x * (∑ i ∈ Finset.Icc 1 n, x ^ (n - i) * fibAB c d i) + fibAB c d (n + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.succ_sub (Finset.mem_Icc.mp hi).2, pow_succ', mul_assoc]
    rw [hsum, add_mul, mul_assoc, ih, fibAB_add_two, pow_succ x (n + 1)]
    ring

private theorem fibAB_conv_step (a b : ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 3), fibAB a b i * fibAB a b (n + 2 - i) =
      a * (∑ i ∈ Finset.range (n + 2), fibAB a b i * fibAB a b (n + 1 - i)) +
        b * (∑ i ∈ Finset.range (n + 1), fibAB a b i * fibAB a b (n - i)) +
        fibAB a b (n + 1) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, fibAB_zero, mul_zero, add_zero]
  rw [show n + 2 - (n + 1) = 1 by omega, fibAB_one, mul_one]
  have h1 :
      ∑ i ∈ Finset.range (n + 2), fibAB a b i * fibAB a b (n + 1 - i) =
        ∑ i ∈ Finset.range (n + 1), fibAB a b i * fibAB a b (n + 1 - i) := by
    rw [Finset.sum_range_succ, Nat.sub_self, fibAB_zero, mul_zero, add_zero]
  rw [h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show n + 2 - i = (n - i) + 2 by omega, show n + 1 - i = (n - i) + 1 by omega,
    fibAB_add_two]
  ring

private theorem disc_mul_fibAB_succ (a b : ℂ) (k : ℕ) :
    (a ^ 2 + 4 * b) * fibAB a b (k + 1) = lucasAB a b (k + 2) + b * lucasAB a b k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lucasAB, fibAB, pow_two]; ring
  | one => simp [lucasAB, fibAB]; ring
  | more k ih₀ ih₁ =>
    have hLk := lucasAB_add_two a b k
    rw [fibAB_add_two a b (k + 1), lucasAB_add_two a b (k + 2)]
    linear_combination a * ih₁ + b * ih₀ - b * hLk

/-- **Lemma 6**: `H_m^{a,b}((-b)ⁿ, 0) = (-1)ⁿ b^{n+1} F_{m-1}^{a,b}`,
stated for `m + 1` (every `m ≥ 1`) and, for `b ≠ 0`, at
`m = 0` with the backward value `F_{-1} = 1/b`.

Source: Emil Daniel Schwab, "Fibonacci Numbers
via Dirichlet Convolution and Lucas Numbers via
Unitary Convolution", Journal of Integer Sequences 28
(2025), Article 25.1.7, Lemma 6. -/
theorem horadamAB_neg_pow_zero (a b : ℂ) (n : ℕ) :
    (∀ m : ℕ, horadamAB a b ((-b) ^ n) 0 (m + 1) =
        (-1) ^ n * b ^ (n + 1) * fibAB a b m) ∧
      (b ≠ 0 → horadamAB a b ((-b) ^ n) 0 0 = (-1) ^ n * b ^ (n + 1) * b⁻¹) := by
  constructor
  · intro m
    induction m using Nat.twoStepInduction with
    | zero => simp [horadamAB, fibAB]
    | one =>
      have hneg : (-b) ^ n = (-1 : ℂ) ^ n * b ^ n := by rw [← neg_one_mul, mul_pow]
      simp only [horadamAB, fibAB, mul_zero, zero_add, mul_one, hneg, pow_succ]
      ring
    | more k ih₀ ih₁ =>
      rw [horadamAB_add_two a b ((-b) ^ n) 0 (k + 1), ih₁, ih₀, fibAB_add_two]
      ring
  · intro hb
    have hneg : (-b) ^ n = (-1 : ℂ) ^ n * b ^ n := by rw [← neg_one_mul, mul_pow]
    simp only [horadamAB, hneg, pow_succ]
    field_simp [hb]

/-- **Theorem 3**: with `α, β` the roots of `x² - ax - b`,
`𝓕_{a,b} = α^Ω ∗ β^Ω`, `𝓛_{a,b} = α^Ω ⊔ β^Ω`, and `±γ` the
roots of `x² + b` (so `𝓕_{0,-b} = γ^Ω ∗ (-γ)^Ω`), for every
prime `p` and every integer `m ≥ 0`:
(i) `𝓕_{a,b}(p^m) = F_{m+1}^{a,b}` and `𝓛_{a,b}(p^m) = 1` for
`m = 0`, `L_m^{a,b}` for `m > 0`; (ii) `[𝓕/𝓛]_D = 𝓕_{0,-b}`, as
`𝓕_{a,b} = 𝓛_{a,b} ∗ 𝓕_{0,-b}`, and
`[𝓛/𝓕]_U = 𝓗^{(0)}_{a,b} = μ_a ∗ 𝓕_{a,b}`, as
`𝓛_{a,b} = 𝓕_{a,b} ⊔ 𝓗^{(0)}_{a,b}` and
`𝓗^{(0)}_{a,b} = μ_a ∗ 𝓕_{a,b}`, where for every prime `p` and
every `m ≥ 0`, `𝓗^{(0)}_{a,b}(p^m) = H_m^{a,b}(1, 0)` and
`μ_a(p^m)` is `1, -a, 0` for `m = 0, 1, ≥ 2`.
Schwab defines these arithmetic functions for complex `a, b` with
`b ≠ 0`; the convolution identities here also hold for `b = 0`.

Source: Emil Daniel Schwab, "Fibonacci Numbers
via Dirichlet Convolution and Lucas Numbers via
Unitary Convolution", Journal of Integer Sequences 28
(2025), Article 25.1.7, Theorem 3. -/
theorem fibLucas_arithmeticFunction_identities (a b α β γ : ℂ)
    (hsum : α + β = a) (hprod : α * β = -b) (hγ : γ ^ 2 = -b) :
    (∀ p m : ℕ, p.Prime →
        (powOmega α * powOmega β) (p ^ m) = fibAB a b (m + 1) ∧
          unitaryConv (powOmega α) (powOmega β) (p ^ m) =
            if m = 0 then 1 else lucasAB a b m) ∧
      powOmega α * powOmega β =
        unitaryConv (powOmega α) (powOmega β) * (powOmega γ * powOmega (-γ)) ∧
      unitaryConv (powOmega α) (powOmega β) =
        unitaryConv (powOmega α * powOmega β)
          (multiplicativeOfPrimePowers (horadamAB a b 1 0)) ∧
      multiplicativeOfPrimePowers (horadamAB a b 1 0) =
        multiplicativeOfPrimePowers (fun m => if m = 0 then 1 else if m = 1 then -a else 0) *
          (powOmega α * powOmega β) := by
  have hF_pp : ∀ p m : ℕ, p.Prime →
      (powOmega α * powOmega β) (p ^ m) = fibAB a b (m + 1) := by
    intro p m hp
    rw [mul_apply_prime_pow _ _ hp m]
    simp only [powOmega_prime_pow _ hp]
    exact sum_root_pow_mul_eq_fibAB_succ hsum hprod m
  have hL_pp : ∀ p m : ℕ, p.Prime →
      unitaryConv (powOmega α) (powOmega β) (p ^ m) = if m = 0 then 1 else lucasAB a b m := by
    intro p m hp
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp only [hm, ↓reduceIte]
      rw [unitaryConv_prime_pow _ _ hp hm, powOmega_one, powOmega_one,
        powOmega_prime_pow _ hp, powOmega_prime_pow _ hp, one_mul, mul_one, add_comm]
      exact root_pow_add_eq_lucasAB hsum hprod m
  have hG_pp : ∀ p m : ℕ, p.Prime →
      (powOmega γ * powOmega (-γ)) (p ^ m) = fibAB 0 (-b) (m + 1) := by
    intro p m hp
    rw [mul_apply_prime_pow _ _ hp m]
    simp only [powOmega_prime_pow _ hp]
    have hγsum : γ + (-γ) = 0 := by ring
    have hγprod : γ * (-γ) = -(-b) := by linear_combination -hγ
    exact sum_root_pow_mul_eq_fibAB_succ hγsum hγprod m
  have hmF : (powOmega α * powOmega β).IsMultiplicative :=
    (isMultiplicative_powOmega α).mul (isMultiplicative_powOmega β)
  have hmL : (unitaryConv (powOmega α) (powOmega β)).IsMultiplicative :=
    isMultiplicative_unitaryConv (isMultiplicative_powOmega α) (isMultiplicative_powOmega β)
  have hmG : (powOmega γ * powOmega (-γ)).IsMultiplicative :=
    (isMultiplicative_powOmega γ).mul (isMultiplicative_powOmega (-γ))
  have hmH : (multiplicativeOfPrimePowers (horadamAB a b 1 0)).IsMultiplicative :=
    isMultiplicative_multiplicativeOfPrimePowers _
  have hmμ :
      (multiplicativeOfPrimePowers
        (fun m => if m = 0 then 1 else if m = 1 then -a else 0)).IsMultiplicative :=
    isMultiplicative_multiplicativeOfPrimePowers _
  have hH_val : ∀ k : ℕ, horadamAB a b 1 0 (k + 1) = b * fibAB a b k := by
    intro k
    simpa only [pow_zero, Nat.zero_add, pow_one, one_mul] using (horadamAB_neg_pow_zero a b 0).1 k
  refine ⟨fun p m hp => ⟨hF_pp p m hp, hL_pp p m hp⟩, ?_, ?_, ?_⟩
  · refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ hmF _ (hmL.mul hmG)).mpr fun p m hp => ?_
    rw [hF_pp p m hp, mul_apply_prime_pow _ _ hp m]
    have hrew :
        ∑ k ∈ Finset.range (m + 1),
            unitaryConv (powOmega α) (powOmega β) (p ^ k) *
              (powOmega γ * powOmega (-γ)) (p ^ (m - k)) =
          ∑ k ∈ Finset.range (m + 1),
            (if k = 0 then 1 else lucasAB a b k) * fibAB 0 (-b) (m - k + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hL_pp p k hp, hG_pp p (m - k) hp]
    rw [hrew]
    clear hrew
    induction m using Nat.twoStepInduction with
    | zero => simp [fibAB]
    | one =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [fibAB, lucasAB]
    | more k ih₀ _ =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.sub_self, show k + 2 - (k + 1) = 1 by omega, Nat.succ_ne_zero, ↓reduceIte]
      have hfib1 : fibAB 0 (-b) (0 + 1) = 1 := rfl
      have hfib2 : fibAB 0 (-b) (1 + 1) = 0 := by simp [fibAB]
      rw [hfib1, hfib2, mul_one, mul_zero, add_zero]
      have hscale :
          ∑ i ∈ Finset.range (k + 1),
              (if i = 0 then 1 else lucasAB a b i) * fibAB 0 (-b) (k + 2 - i + 1) =
            -b * ∑ i ∈ Finset.range (k + 1),
              (if i = 0 then 1 else lucasAB a b i) * fibAB 0 (-b) (k - i + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show k + 2 - i + 1 = (k - i + 1) + 2 by omega, fibAB_add_two 0 (-b)]
        ring
      rw [hscale, ← ih₀]
      have hL := lucasAB_succ_eq_fibAB_add_b_mul_fibAB a b (k + 1)
      linear_combination -hL
  · refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ hmL _
      (isMultiplicative_unitaryConv hmF hmH)).mpr fun p m hp => ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [hL_pp p m hp, unitaryConv_prime_pow _ _ hp hm, hmF.map_one, hmH.map_one,
        one_mul, mul_one, hF_pp p m hp, multiplicativeOfPrimePowers_prime_pow _ hp hm]
      simp only [hm, ↓reduceIte]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [hH_val k, lucasAB_succ_eq_fibAB_add_b_mul_fibAB a b k]
      ring
  · refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ hmH _ (hmμ.mul hmF)).mpr fun p m hp => ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp [hmH.map_one, (hmμ.mul hmF).map_one]
    · rw [multiplicativeOfPrimePowers_prime_pow _ hp hm, mul_apply_prime_pow _ _ hp m]
      have hterm : ∀ k ∈ Finset.range (m + 1),
          multiplicativeOfPrimePowers
              (fun j => if j = 0 then 1 else if j = 1 then -a else 0) (p ^ k) *
            (powOmega α * powOmega β) (p ^ (m - k)) =
          (if k = 0 then 1 else if k = 1 then -a else 0) * fibAB a b (m - k + 1) := by
        intro k _
        rw [hF_pp p (m - k) hp]
        rcases eq_or_ne k 0 with rfl | hk
        · simp
        · rw [multiplicativeOfPrimePowers_prime_pow _ hp hk]
      rw [Finset.sum_congr rfl hterm]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      cases k with
      | zero =>
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [horadamAB, fibAB]
      | succ k =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hzero :
            ∑ i ∈ Finset.range (k + 1),
                (if i + 1 + 1 = 0 then (1 : ℂ) else if i + 1 + 1 = 1 then -a else 0) *
                  fibAB a b ((k + 1).succ - (i + 1 + 1) + 1) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          simp
        rw [hzero, zero_add]
        simp only [Nat.sub_zero, Nat.zero_add, one_ne_zero, ↓reduceIte, one_mul,
          show (k + 1).succ - 1 = k + 1 by omega,
          show (k + 1).succ = k + 2 by omega]
        rw [hH_val (k + 1), fibAB_add_two a b (k + 1)]
        ring

/-- **Theorem 13**: for the roots `α, β` of `x² - ax - b`,
neither a zero of `x² - cx - d`,
`∑_{i=1}^n L_{n-i}^{a,b} F_i^{c,d} =
(α^{n+1} - α F_{n+1}^{c,d} - d F_n^{c,d})/(α² - cα - d) +
(β^{n+1} - β F_{n+1}^{c,d} - d F_n^{c,d})/(β² - cβ - d)`.

Source: Emil Daniel Schwab, "Fibonacci Numbers
via Dirichlet Convolution and Lucas Numbers via
Unitary Convolution", Journal of Integer Sequences 28
(2025), Article 25.1.7, Theorem 13. -/
theorem sum_lucasAB_mul_fibAB (a b c d α β : ℂ) (hsum : α + β = a)
    (hprod : α * β = -b) (hα : α ^ 2 - c * α - d ≠ 0) (hβ : β ^ 2 - c * β - d ≠ 0)
    (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, lucasAB a b (n - i) * fibAB c d i =
      (α ^ (n + 1) - α * fibAB c d (n + 1) - d * fibAB c d n) / (α ^ 2 - c * α - d) +
        (β ^ (n + 1) - β * fibAB c d (n + 1) - d * fibAB c d n) / (β ^ 2 - c * β - d) := by
  rw [← sum_pow_mul_fibAB c d α hα n, ← sum_pow_mul_fibAB c d β hβ n, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← root_pow_add_eq_lucasAB hsum hprod (n - i)]
  ring

/-- **Theorem 15** (Szakács): `Δ ∑_{i=0}^n F_i F_{n-i} =
(n + 1) L_n - 2 F_{n+1}` with `Δ = a² + 4b`, for the
`(a, b)`-Fibonacci and Lucas numbers. The paper's
hypothesis `Δ ≠ 0` is dropped: at `Δ = 0` both sides
vanish.

Source: Emil Daniel Schwab, "Fibonacci Numbers
via Dirichlet Convolution and Lucas Numbers via
Unitary Convolution", Journal of Integer Sequences 28
(2025), Article 25.1.7, Theorem 15, quoting
T. Szakács, "Convolution of second order linear
recursive sequences II", Communications in
Mathematics 25 (2017), 137–148, Theorem 4. -/
theorem disc_mul_sum_fibAB_mul_fibAB (a b : ℂ) (n : ℕ) :
    (a ^ 2 + 4 * b) * ∑ i ∈ Finset.range (n + 1), fibAB a b i * fibAB a b (n - i) =
      (n + 1) * lucasAB a b n - 2 * fibAB a b (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fibAB, lucasAB]
  | one =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [fibAB, lucasAB]
    ring
  | more k ih₀ ih₁ =>
    have hstep := fibAB_conv_step a b k
    have hdisc := disc_mul_fibAB_succ a b k
    have hL := lucasAB_add_two a b k
    have hF := fibAB_add_two a b (k + 1)
    push_cast at ih₁ ⊢
    linear_combination (a ^ 2 + 4 * b) * hstep + a * ih₁ + b * ih₀ + hdisc -
      ((k : ℂ) + 2) * hL + 2 * hF

end MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesWanted
