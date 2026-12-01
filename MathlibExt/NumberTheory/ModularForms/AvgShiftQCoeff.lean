/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import MathlibExt.NumberTheory.ModularForms.CuspFormConj
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.RootsOfUnity.Complex
import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0

/-!
# Averaging translates and `q`-coefficients

For `p > 0` and `F : ℍ → ℂ`, `ModularForm.avgFun p F` is the average of the translates
`τ ↦ F (τ + b / p)` for `0 ≤ b < p`. If `F` has a `q`-expansion `∑ a n * q ^ n` with
`q = exp (2 * π * I * τ)`, the average keeps the terms with `p ∣ n`, since the average of
`exp (2 * π * I * b * n / p)` over `b < p` is `1` when `p ∣ n` and `0` otherwise. So, for
`p > 0`, `F - avgFun p F` has the coefficients `if ¬ p ∣ n then a n else 0`
(`ModularForm.hasSum_sub_avgFun`). For a list `l` of positive integers, removing the averages
for the members of `l` one after another keeps the coefficients whose index is divisible by no
member of `l` (`ModularForm.hasSum_foldr_sub_avgFun`). For `N > 0` and a cusp form on `Γ₀(N)`
whose coefficients vanish at every index prime to `N`, doing this for the prime factors of `N`
leaves `0` (`CuspForm.foldr_sub_avgFun_eq_zero`).

This is a step of the proof of the Atkin–Lehner main lemma in D. Carlton,
*On a Result of Atkin and Lehner*, arXiv:math/9903131, §2, proof of Theorem 1.
-/

@[expose] public section

set_option autoImplicit false

open UpperHalfPlane
open scoped Real

noncomputable section

namespace ModularForm

-- The average `p⁻¹ * ∑ b < p, F (τ + b / p)` of the translates of `F` by the multiples of `1 / p`.
def avgFun (p : ℕ) (F : ℍ → ℂ) (τ : ℍ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, F (((b : ℝ) / p) +ᵥ τ)

-- Translating by `b / p` multiplies the `q`-parameter by the `b`-th power of `exp (2πi / p)`.
private theorem qParam_vadd (p b : ℕ) (τ : ℍ) :
    Function.Periodic.qParam 1 ((((b : ℝ) / p) +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 τ * Complex.exp (2 * π * Complex.I / p) ^ b := by
  rw [coe_vadd, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

-- For `p > 0`, the average over `b < p` of `ζ ^ (n * b)`, for `ζ = exp (2πi / p)`, is `1` if
-- `p ∣ n` and `0` otherwise.
private theorem inv_mul_sum_pow_pow {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, (Complex.exp (2 * π * Complex.I / p) ^ n) ^ b =
      if p ∣ n then 1 else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne'
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd n).mpr h]
    simp [hp']
  · have h1 : Complex.exp (2 * π * Complex.I / p) ^ n ≠ 1 := fun h' =>
      h ((hζ.pow_eq_one_iff_dvd n).mp h')
    have h2 : (Complex.exp (2 * π * Complex.I / p) ^ n) ^ p = 1 := by
      rw [← pow_mul, mul_comm n p, pow_mul, hζ.pow_eq_one, one_pow]
    rw [geom_sum_eq h1, h2, sub_self, zero_div, mul_zero]

-- One step: for `p > 0`, if `F` has the `q`-expansion `∑ a n * q ^ n`, then `F - avgFun p F`
-- has the `q`-expansion with coefficients `if ¬ p ∣ n then a n else 0`.
theorem hasSum_sub_avgFun {p : ℕ} (hp : 0 < p) {F : ℍ → ℂ} {a : ℕ → ℂ}
    (hF : ∀ τ : ℍ, HasSum (fun n => a n * Function.Periodic.qParam 1 τ ^ n) (F τ)) (τ : ℍ) :
    HasSum (fun n => (if ¬ p ∣ n then a n else 0) * Function.Periodic.qParam 1 τ ^ n)
      ((F - avgFun p F) τ) := by
  have hsum : HasSum (fun n => (p : ℂ)⁻¹ * ∑ b ∈ Finset.range p,
      a n * Function.Periodic.qParam 1 τ ^ n * (Complex.exp (2 * π * Complex.I / p) ^ n) ^ b)
      (avgFun p F τ) := by
    rw [avgFun]
    refine HasSum.mul_left _ (hasSum_sum fun b _ => ?_)
    have h := hF (((b : ℝ) / p) +ᵥ τ)
    rw [qParam_vadd] at h
    convert h using 1
    funext n
    ring
  have hcoeff : ∀ n, (p : ℂ)⁻¹ * ∑ b ∈ Finset.range p,
      a n * Function.Periodic.qParam 1 τ ^ n * (Complex.exp (2 * π * Complex.I / p) ^ n) ^ b =
        (if p ∣ n then a n else 0) * Function.Periodic.qParam 1 τ ^ n := by
    intro n
    rw [← Finset.mul_sum, mul_left_comm, inv_mul_sum_pow_pow hp n]
    split_ifs <;> ring
  simp only [hcoeff] at hsum
  convert (hF τ).sub hsum using 1
  funext n
  by_cases h : p ∣ n <;> simp [h]

-- For a list `l` of positive integers, removing the averages for the members of `l` one after
-- another keeps the `q`-coefficients whose index is divisible by no member of `l`.
private theorem hasSum_foldr_of_hasSum {F : ℍ → ℂ} {a : ℕ → ℂ}
    (hF : ∀ τ : ℍ, HasSum (fun n => a n * Function.Periodic.qParam 1 τ ^ n) (F τ)) :
    ∀ (l : List ℕ), (∀ p ∈ l, 0 < p) → ∀ τ : ℍ,
      HasSum (fun n => (if ∀ p ∈ l, ¬ p ∣ n then a n else 0) *
        Function.Periodic.qParam 1 τ ^ n) (l.foldr (fun p G => G - avgFun p G) F τ)
  | [], _, τ => by simpa using hF τ
  | p :: l, hl, τ => by
    have ih := hasSum_foldr_of_hasSum hF l (fun q hq => hl q (by simp [hq]))
    have h := hasSum_sub_avgFun (hl p (by simp)) ih τ
    simp only [List.foldr_cons]
    convert h using 2 with n
    by_cases h1 : p ∣ n <;> simp [h1]

-- For a modular form `f` for a group with strict period `1` and a list `l` of positive integers,
-- removing the averages for the members of `l` one after another keeps the `q`-coefficients of
-- `f` whose index is divisible by no member of `l`.
theorem hasSum_foldr_sub_avgFun {F : Type*} [FunLike F ℍ ℂ] {Γ : Subgroup (GL (Fin 2) ℝ)}
    {k : ℤ} [ModularFormClass F Γ k] (f : F) (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) (l : List ℕ)
    (hl : ∀ p ∈ l, 0 < p) (τ : ℍ) :
    HasSum (fun n => (if ∀ p ∈ l, ¬ p ∣ n then ModularFormClass.qCoeff f n else 0) *
        Function.Periodic.qParam 1 τ ^ n) (l.foldr (fun p G => G - avgFun p G) (⇑f) τ) :=
  haveI : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  hasSum_foldr_of_hasSum (fun τ => ModularForm.hasSum_qExpansion f one_pos hΓ τ) l hl τ

end ModularForm

namespace CuspForm

-- For `N > 0`, if the `q`-coefficients of a cusp form `f` on `Γ₀(N)` vanish at every index prime
-- to `N`, then removing the averages for the prime factors of `N` one after another leaves `0`.
theorem foldr_sub_avgFun_eq_zero {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) k)
    (hf : ∀ n : ℕ, n.Coprime N → ModularFormClass.qCoeff f n = 0) :
    N.primeFactors.toList.foldr (fun p F => F - ModularForm.avgFun p F) (⇑f) = 0 := by
  funext τ
  have h := ModularForm.hasSum_foldr_sub_avgFun f
    (CongruenceSubgroup.one_mem_strictPeriods_Gamma0 N) N.primeFactors.toList
    (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hp)).pos) τ
  have hzero : ∀ n : ℕ, (if ∀ p ∈ N.primeFactors.toList, ¬ p ∣ n then
      ModularFormClass.qCoeff f n else 0) * Function.Periodic.qParam 1 τ ^ n = 0 := by
    intro n
    split_ifs with hn
    · rw [hf n (Nat.coprime_of_dvd fun p hp hpn hpN => hn p (Finset.mem_toList.mpr
        (Nat.mem_primeFactors.mpr ⟨hp, hpN, NeZero.ne N⟩)) hpn), zero_mul]
    · rw [zero_mul]
  simp only [hzero] at h
  rw [Pi.zero_apply]
  exact h.unique hasSum_zero

end CuspForm

end
