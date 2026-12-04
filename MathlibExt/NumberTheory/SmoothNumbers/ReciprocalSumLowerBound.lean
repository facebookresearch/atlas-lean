/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.SmoothNumbers

import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Lower bounds for reciprocal sums over factored integers

Split the prime factors of each integer at the cutoff into allowed and excluded primes.
This compares the harmonic number with a product of two restricted reciprocal sums.
Mathlib's finite Euler product then gives a logarithmic lower bound for the allowed sum.

The proofs are adapted from the Formal-Math repository's formalization of Andrew Granville,
Dimitris Koukoulopoulos, and Kaisa Matomäki, *When the sieve works* (2012), arXiv:1205.0413v1.
-/

open scoped BigOperators

namespace Nat

/-- The harmonic number at `N` is at most the product of the reciprocal sums up to `N`
over integers factored by `P` and by the excluded primes up to `N`, respectively. -/
public theorem harmonic_le_sum_inv_factoredNumbers_mul_sum_inv (N : ℕ) (P : Finset ℕ) :
    (harmonic N : ℝ) ≤
      (∑ a ∈ (Finset.Icc 1 N).filter (· ∈ factoredNumbers P), (a : ℝ)⁻¹) *
      (∑ b ∈ (Finset.Icc 1 N).filter (· ∈ factoredNumbers (primesLE N \ P)), (b : ℝ)⁻¹) := by
  let E := primesLE N \ P
  let split (n : ℕ) : ℕ × ℕ :=
    ((n.primeFactorsList.filter (· ∈ P)).prod, (n.primeFactorsList.filter (· ∈ E)).prod)
  have hmul (n : ℕ) (hn : n ∈ Finset.Icc 1 N) : (split n).1 * (split n).2 = n := by
    have hn' := Finset.mem_Icc.mp hn
    have hfilter : n.primeFactorsList.filter (· ∈ E) = n.primeFactorsList.filter (· ∉ P) := by
      apply List.filter_congr
      intro p hp
      have hpn := (mem_primeFactorsList (Nat.ne_of_gt hn'.1)).mp hp
      have hpN : p ∈ primesLE N := mem_primesLE.mpr ⟨(le_of_dvd hn'.1 hpn.2).trans hn'.2, hpn.1⟩
      simp [E, hpN]
    dsimp only [split]
    rw [hfilter]
    simpa only [List.map_id_fun, id_eq, prod_primeFactorsList (Nat.ne_of_gt hn'.1)] using
      List.prod_map_filter_mul_prod_map_filter_not (· ∈ P) id n.primeFactorsList
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.sum_mul_sum,
    ← Finset.sum_product _ _ (fun ab : ℕ × ℕ ↦ (ab.1 : ℝ)⁻¹ * (ab.2 : ℝ)⁻¹)]
  refine Finset.sum_le_sum_of_injOn split ?_ ?_ ?_ ?_
  · intro i hi j hj hij
    rw [← hmul i hi, ← hmul j hj, hij]
  · intro ab hab
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hab
    have hn' := Finset.mem_Icc.mp hn
    have hleft := prod_mem_factoredNumbers P n
    have hright := prod_mem_factoredNumbers E n
    have h₁ : (split n).1 ∣ n := ⟨(split n).2, (hmul n hn).symm⟩
    have h₂ : (split n).2 ∣ n := ⟨(split n).1, by rw [mul_comm, hmul n hn]⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.pos_of_ne_zero (ne_zero_of_mem_factoredNumbers hleft), (le_of_dvd hn'.1 h₁).trans hn'.2⟩, hleft⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.pos_of_ne_zero (ne_zero_of_mem_factoredNumbers hright), (le_of_dvd hn'.1 h₂).trans hn'.2⟩, hright⟩⟩
  · intro n hn
    rw [Rat.cast_inv, Rat.cast_natCast, ← mul_inv, ← Nat.cast_mul, hmul n hn]
  · intro ab _ _
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- For a nonnegative real cutoff `x`, the reciprocal sum of the `P`-factored integers
up to `x` is at least `log x` times the Euler product over the excluded primes up to `x`. -/
public theorem log_mul_prod_one_sub_inv_le_sum_inv_factoredNumbers {x : ℝ}
    (hx : 0 ≤ x) (P : Finset ℕ) :
    Real.log x * (∏ p ∈ primesLE ⌊x⌋₊ \ P, (1 - (p : ℝ)⁻¹)) ≤
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ factoredNumbers P), (n : ℝ)⁻¹ := by
  let E := primesLE ⌊x⌋₊ \ P
  let B := (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ factoredNumbers E)
  have hE (p : ℕ) (hp : p ∈ E) : p.Prime :=
    prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
  have hinv {p : ℕ} (hp : p.Prime) : (p : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.one_lt)
  let f : ℕ →*₀ ℝ := invMonoidWithZeroHom.comp (Nat.castRingHom ℝ).toMonoidWithZeroHom
  have hnorm {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p))]
    exact hinv hp
  have hs : HasSum (fun n : factoredNumbers E ↦ (n.val : ℝ)⁻¹)
      (∏ p ∈ E, (1 - (p : ℝ)⁻¹)⁻¹) := by
    have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f := f.toMonoidHom) hnorm E).2
    rw [Finset.filter_true_of_mem hE] at hs
    exact hs
  have hsum : (∑ n ∈ B, (n : ℝ)⁻¹) ≤ (∏ p ∈ E, (1 - (p : ℝ)⁻¹))⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← Finset.sum_subtype_of_mem (p := (· ∈ factoredNumbers E))
      (fun n : ℕ ↦ (n : ℝ)⁻¹) (fun _ hn ↦ (Finset.mem_filter.mp hn).2)]
    exact sum_le_hasSum _ (fun n _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n.val)) hs
  have hpos : 0 < ∏ p ∈ E, (1 - (p : ℝ)⁻¹) :=
    Finset.prod_pos fun p hp ↦ sub_pos.mpr (hinv (hE p hp))
  refine (le_div_iff₀ hpos).mp ((log_le_harmonic_floor x hx).trans
    ((harmonic_le_sum_inv_factoredNumbers_mul_sum_inv ⌊x⌋₊ P).trans ?_))
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hsum (Finset.sum_nonneg fun n _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n))

end Nat
