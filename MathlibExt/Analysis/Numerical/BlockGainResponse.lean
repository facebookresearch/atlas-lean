/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unit response under aligned block contraction

For nonnegative gains bounded above by `B ≥ 1`, a restarted finite response to
unit input is bounded by the homogeneous product times the starting value plus
`n * B^n`. If the gain products on aligned blocks of length `p > 0` are at most
`ρ < 1`, this estimate gives a uniform bound on the zero-initial unit response.
The individual gains need not be contractive, and no hypothesis is imposed on
products starting inside a block other than the single-gain bound.
-/

public section

open BigOperators

/-- A finite restart estimate for a scalar recurrence with unit input. -/
theorem unit_response_le_gain_product_add (q r : ℕ → ℝ) {B : ℝ} (hB : 1 ≤ B)
    (hq : ∀ k, 0 ≤ q k) (hcap : ∀ k, q k ≤ B)
    (step : ∀ k, r (k + 1) = q k * r k + 1) (N n : ℕ) :
    r (N + n) ≤ (∏ k ∈ Finset.range n, q (N + k)) * r N + (n : ℝ) * B ^ n := by
  have B0 : 0 ≤ B := zero_le_one.trans hB
  induction n with
  | zero => simp
  | succ n ih =>
    have e0 : 0 ≤ (n : ℝ) * B ^ n := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg B0 _)
    have error : q (N + n) * ((n : ℝ) * B ^ n) + 1 ≤ ((n : ℝ) + 1) * B ^ (n + 1) := calc
      q (N + n) * ((n : ℝ) * B ^ n) + 1 ≤ B * ((n : ℝ) * B ^ n) + B ^ (n + 1) :=
        add_le_add (mul_le_mul_of_nonneg_right (hcap _) e0) (one_le_pow₀ hB)
      _ = ((n : ℝ) + 1) * B ^ (n + 1) := by rw [pow_succ]; ring
    rw [Nat.add_succ, Finset.prod_range_succ, Nat.cast_succ]
    calc
      r (N + n + 1) = q (N + n) * r (N + n) + 1 := step _
      _ ≤ q (N + n) * ((∏ k ∈ Finset.range n, q (N + k)) * r N + (n : ℝ) * B ^ n) + 1 :=
        add_le_add (mul_le_mul_of_nonneg_left ih (hq _)) (le_refl _)
      _ = ((∏ k ∈ Finset.range n, q (N + k)) * q (N + n)) * r N +
          (q (N + n) * ((n : ℝ) * B ^ n) + 1) := by ring
      _ ≤ _ := add_le_add (le_refl _) error

private theorem gain_product_le_pow (q : ℕ → ℝ) {B : ℝ} (B0 : 0 ≤ B)
    (hq : ∀ k, 0 ≤ q k) (hcap : ∀ k, q k ≤ B) (N n : ℕ) :
    (∏ k ∈ Finset.range n, q (N + k)) ≤ B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul ih (hcap _) (hq _) (pow_nonneg B0 _)

/-- A bound at every time from a gain cap and a contracting product on each aligned block.
With `S = p * B^p`, the bound is `B^p * (S / (1 - ρ)) + S`. -/
theorem unit_response_le_of_aligned_block_products (q r : ℕ → ℝ)
    {B ρ : ℝ} (hB : 1 ≤ B) (hq : ∀ k, 0 ≤ q k) (hcap : ∀ k, q k ≤ B)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (p : ℕ) (hp : 0 < p)
    (block : ∀ m, (∏ k ∈ Finset.range p, q (p * m + k)) ≤ ρ)
    (hzero : r 0 = 0) (step : ∀ k, r (k + 1) = q k * r k + 1) (n : ℕ) :
    r n ≤ B ^ p * (((p : ℝ) * B ^ p) / (1 - ρ)) + (p : ℝ) * B ^ p := by
  let S := (p : ℝ) * B ^ p
  let K := S / (1 - ρ)
  have B0 : 0 ≤ B := zero_le_one.trans hB
  have S0 : 0 ≤ S := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg B0 _)
  have denominator : 0 < 1 - ρ := sub_pos.mpr hρ
  have K0 : 0 ≤ K := div_nonneg S0 denominator.le
  have steady : ρ * K + S = K := by
    have h : K * (1 - ρ) = S := div_mul_cancel₀ S denominator.ne'
    nlinarith [h]
  have r0 (k : ℕ) : 0 ≤ r k := by
    induction k with
    | zero => rw [hzero]
    | succ k ih =>
      rw [step k]
      exact add_nonneg (mul_nonneg (hq k) ih) zero_le_one
  have endpoint (m : ℕ) : r (p * m) ≤ K := by
    induction m with
    | zero => simpa only [Nat.mul_zero, hzero] using K0
    | succ m ih =>
      rw [Nat.mul_succ]
      calc
        r (p * m + p) ≤ (∏ k ∈ Finset.range p, q (p * m + k)) * r (p * m) + S :=
          unit_response_le_gain_product_add q r hB hq hcap step (p * m) p
        _ ≤ ρ * K + S := add_le_add (mul_le_mul (block m) ih (r0 _) hρ0) (le_refl _)
        _ = K := steady
  let m := n / p
  let j := n % p
  have hj : j ≤ p := (Nat.mod_lt n hp).le
  have decomp : p * m + j = n := Nat.div_add_mod n p
  have pows : B ^ j ≤ B ^ p := pow_le_pow_right₀ hB hj
  have prefixBound : (∏ k ∈ Finset.range j, q (p * m + k)) ≤ B ^ p :=
    (gain_product_le_pow q B0 hq hcap (p * m) j).trans pows
  have prefixError : (j : ℝ) * B ^ j ≤ S :=
    mul_le_mul (Nat.cast_le.mpr hj) pows (pow_nonneg B0 _) (Nat.cast_nonneg _)
  calc
    r n = r (p * m + j) := congrArg r decomp.symm
    _ ≤ (∏ k ∈ Finset.range j, q (p * m + k)) * r (p * m) + (j : ℝ) * B ^ j :=
      unit_response_le_gain_product_add q r hB hq hcap step (p * m) j
    _ ≤ B ^ p * K + S :=
      add_le_add (mul_le_mul prefixBound (endpoint m) (r0 _) (pow_nonneg B0 _)) prefixError
    _ = _ := rfl
