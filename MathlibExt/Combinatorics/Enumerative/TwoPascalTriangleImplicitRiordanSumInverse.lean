/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Inverse
import MathlibExt.Combinatorics.Enumerative.RiordanArraySum

/-!
# Inversion of an implicit Riordan array sum

The coefficient of a power series is recovered from the coefficients of its
transform under an implicit Riordan array.

Statements from Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*,
Journal of Integer Sequences 28 (2025), Article 25.3.5.
-/

open PowerSeries

namespace MetaMathlibExt

/-- The scaled δ-lemma, division-free: `(s+1)` times the coefficient vanishes.
Adapted from `hli_delta` in `HermiteLagrangeSeries` (which is over `ℂ`);
the factor `(s+1)` can only be cancelled in characteristic zero.
Stated for a pair `V * u = 1` so it applies over any commutative ring. -/
private theorem delta_scaled {R : Type*} [CommRing R]
    (u V : PowerSeries R) (hvu : V * u = 1) (s : ℕ) :
    ((s + 1 : ℕ) : R) * coeff (s + 1) ((V ^ (s + 2)) * derivative (X * u)) = 0 := by
  have hf : derivative (X * u) = u + X * derivative u := by
    have hL := PowerSeries.derivative.leibniz X u
    rw [PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one, add_comm] at hL
    exact hL
  have hL2 := PowerSeries.derivative.leibniz (V) u
  rw [smul_eq_mul, smul_eq_mul, hvu, PowerSeries.derivative_one] at hL2
  have hrel : V * derivative u + derivative (V) * u = 0 := by
    linear_combination -hL2
  have hvr : V ^ (s + 2) * u = V ^ (s + 1) := by
    have hps : s + 2 = (s + 1) + 1 := by omega
    rw [hps, pow_succ, mul_assoc, hvu, mul_one]
  have hexpand : (V ^ (s + 2)) * derivative (X * u)
      = V ^ (s + 1) + X * (V ^ (s + 2) * derivative u) := by
    rw [hf]
    linear_combination hvr
  have e1 : V * derivative u = -(derivative (V) * u) :=
    eq_neg_of_add_eq_zero_left hrel
  have hvr2 : V ^ (s + 1) * u = V ^ s := by
    rw [pow_succ, mul_assoc, hvu, mul_one]
  have h3 : V ^ (s + 1) * (derivative (V) * u)
      = V ^ s * derivative (V) := by
    have h4 : V ^ (s + 1) * (derivative (V) * u)
        = (V ^ (s + 1) * u) * derivative (V) := by ring
    rw [h4, hvr2]
  have hstep : V ^ (s + 2) * derivative u
      = -(V ^ s * derivative (V)) := by
    have h2 : V ^ (s + 2) * derivative u
        = V ^ (s + 1) * (V * derivative u) := by ring
    rw [h2, e1, mul_neg, h3]
  have hD : derivative (X * V ^ (s + 1))
      = V ^ (s + 1) + X *
          (C ((s + 1 : ℕ) : R) * (V ^ s * derivative (V))) := by
    have hL := PowerSeries.derivative.leibniz X (V ^ (s + 1))
    rw [PowerSeries.derivative_X, PowerSeries.derivative_pow, Nat.add_sub_cancel] at hL
    rw [smul_eq_mul, smul_eq_mul, mul_one] at hL
    have hC : ((s + 1 : ℕ) : PowerSeries R) = C ((s + 1 : ℕ) : R) :=
      (map_natCast _ _).symm
    rw [hC] at hL
    linear_combination hL
  have hDc := congrArg (coeff (s + 1)) hD
  rw [coeff_derivative, coeff_succ_X_mul, map_add,
    coeff_succ_X_mul, coeff_C_mul] at hDc
  have hgoal : coeff (s + 1) ((V ^ (s + 2)) * derivative (X * u))
      = coeff (s + 1) (V ^ (s + 1)) - coeff s (V ^ s * derivative (V)) := by
    rw [hexpand, map_add, coeff_succ_X_mul, hstep, map_neg, sub_eq_add_neg]
  rw [hgoal]
  linear_combination hDc

/-- Derivative of a constant multiple. -/
private theorem derivative_C_mul' {R : Type*} [CommRing R]
    (a : R) (f : PowerSeries R) :
    derivative (C a * f) = C a * derivative f := by
  have hL := PowerSeries.derivative.leibniz (C a) f
  rw [smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero] at hL
  exact hL

/-- The `r = 0` case of the δ-lemma, direct. -/
private theorem delta_zero {K : Type*} [Field K] (u : PowerSeries K)
    (hu : constantCoeff u ≠ 0) :
    coeff 0 (u⁻¹ * derivative (X * u)) = 1 := by
  have hvu : u⁻¹ * u = 1 := PowerSeries.inv_mul_cancel u hu
  have hf : derivative (X * u) = u + X * derivative u := by
    have hL := PowerSeries.derivative.leibniz X u
    rw [PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one, add_comm] at hL
    exact hL
  have h0 : constantCoeff (u⁻¹ * derivative (X * u)) = 1 := by
    rw [hf, mul_add, map_add]
    have e1 : constantCoeff (u⁻¹ * u) = 1 := by rw [hvu, map_one]
    have e2 : constantCoeff (u⁻¹ * (X * derivative u)) = 0 := by
      rw [show u⁻¹ * (X * derivative u) = X * (u⁻¹ * derivative u) by ring,
        map_mul, constantCoeff_X, zero_mul]
    rw [e1, e2, add_zero]
  rw [← h0, coeff_zero_eq_constantCoeff_apply]

/-- `PowerSeries.map` commutes with the formal derivative. -/
private theorem map_derivative {A B : Type*} [CommRing A] [CommRing B] (e : A →+* B)
    (S : PowerSeries A) :
    PowerSeries.map e (derivative S) = derivative (PowerSeries.map e S) := by
  ext n
  simp only [coeff_map, coeff_derivative, map_mul, map_add, map_natCast, map_one]

/-- The universal series with constant term `1` over indeterminates. -/
private noncomputable def univSeries : PowerSeries (MvPolynomial ℕ ℤ) :=
  1 + X * mk (fun i => MvPolynomial.X i)

private theorem univSeries_const : constantCoeff univSeries = 1 := by
  change constantCoeff (1 + X * mk (fun i => MvPolynomial.X i)) = 1
  rw [map_add, map_one, map_mul, constantCoeff_X, zero_mul, add_zero]

private theorem univSeries_unit : IsUnit univSeries :=
  isUnit_iff_constantCoeff.mpr (by rw [univSeries_const]; exact isUnit_one)

private noncomputable def univInv : PowerSeries (MvPolynomial ℕ ℤ) :=
  ((univSeries_unit.unit⁻¹ : (PowerSeries (MvPolynomial ℕ ℤ))ˣ) :
    PowerSeries (MvPolynomial ℕ ℤ))

private theorem univInv_mul : univInv * univSeries = 1 := by
  change ((univSeries_unit.unit⁻¹ : (PowerSeries (MvPolynomial ℕ ℤ))ˣ) :
      PowerSeries (MvPolynomial ℕ ℤ)) * univSeries = 1
  have h := Units.inv_mul univSeries_unit.unit
  rw [univSeries_unit.unit_spec] at h
  exact h

private theorem univSeries_coeff_succ (n : ℕ) :
    coeff (n + 1) univSeries = MvPolynomial.X n := by
  change coeff (n + 1) (1 + X * mk (fun i => MvPolynomial.X i)) = MvPolynomial.X n
  rw [map_add, coeff_succ_X_mul, coeff_mk]
  have h1 : coeff (n + 1) (1 : PowerSeries (MvPolynomial ℕ ℤ)) = 0 := by
    rw [coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
  rw [h1, zero_add]

/-- The unscaled δ-lemma over the universal domain. -/
private theorem delta_universal (s : ℕ) :
    coeff (s + 1) ((univInv ^ (s + 2)) * derivative (X * univSeries)) = 0 := by
  have hscaled := delta_scaled univSeries univInv univInv_mul s
  have hne : ((s + 1 : ℕ) : MvPolynomial ℕ ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
  have h0 : ((s + 1 : ℕ) : MvPolynomial ℕ ℤ) *
      coeff (s + 1) ((univInv ^ (s + 2)) * derivative (X * univSeries))
      = ((s + 1 : ℕ) : MvPolynomial ℕ ℤ) * 0 := by rw [hscaled, mul_zero]
  exact mul_left_cancel₀ hne h0

/-- The δ-lemma for series with constant term `1` over a field, by transport. -/
private theorem delta_const_one {K : Type*} [Field K] (w : PowerSeries K)
    (hw : constantCoeff w = 1) (s : ℕ) :
    coeff (s + 1) ((w⁻¹ ^ (s + 2)) * derivative (X * w)) = 0 := by
  let e : MvPolynomial ℕ ℤ →+* K :=
    MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => coeff (i + 1) w)
  have hmapU : PowerSeries.map e univSeries = w := by
    ext n
    rcases n with _ | n
    · rw [coeff_map, coeff_zero_eq_constantCoeff_apply, univSeries_const, map_one,
        coeff_zero_eq_constantCoeff_apply, hw]
    · rw [coeff_map, univSeries_coeff_succ]
      change MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => coeff (i + 1) w)
        (MvPolynomial.X n) = _
      rw [MvPolynomial.eval₂Hom_X']
  have hw0 : constantCoeff w ≠ 0 := by rw [hw]; exact one_ne_zero
  have hmapV : PowerSeries.map e univInv = w⁻¹ :=
    (PowerSeries.eq_inv_iff_mul_eq_one hw0).mpr (by
      have h := congrArg (PowerSeries.map e) univInv_mul
      rw [map_mul, map_one, hmapU] at h
      exact h)
  have hLHS : PowerSeries.map e ((univInv ^ (s + 2)) * derivative (X * univSeries))
      = (w⁻¹ ^ (s + 2)) * derivative (X * w) := by
    rw [map_mul, map_pow, map_derivative, map_mul, map_X, hmapV, hmapU]
  have hcongr := congrArg (coeff (s + 1)) hLHS
  rw [coeff_map, delta_universal, map_zero] at hcongr
  exact hcongr.symm

/-- If `u(0) ≠ 0`, then `[t^r]((u⁻¹)^(r+1) · (X·u)') = 1` when `r = 0`, and `0` otherwise. -/
private theorem delta_general {K : Type*} [Field K] (u : PowerSeries K)
    (hu : constantCoeff u ≠ 0) (r : ℕ) :
    coeff r ((u⁻¹ ^ (r + 1)) * derivative (X * u)) = if r = 0 then 1 else 0 := by
  rcases r with _ | s
  · rw [ite_eq_left rfl]
    simpa using delta_zero u hu
  · rw [ite_eq_right (Nat.succ_ne_zero s)]
    change coeff (s + 1) ((u⁻¹ ^ (s + 2)) * derivative (X * u)) = 0
    set c : K := constantCoeff u with hc
    have hwinv : (C c⁻¹ * u)⁻¹ = C c * u⁻¹ := by
      refine ((PowerSeries.eq_inv_iff_mul_eq_one ?_).mpr ?_).symm
      · rw [map_mul, constantCoeff_C, ← hc]
        exact mul_ne_zero (inv_ne_zero hu) hu
      · rw [mul_comm]
        have h1 : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u hu
        have h2 : c⁻¹ * c = 1 := inv_mul_cancel₀ hu
        calc (C c⁻¹ * u) * (C c * u⁻¹) = (C c⁻¹ * C c) * (u * u⁻¹) := by ring
          _ = 1 := by rw [← map_mul, h2, map_one, h1, mul_one]
    have hw1 : constantCoeff (C c⁻¹ * u) = 1 := by
      rw [map_mul, constantCoeff_C, ← hc, inv_mul_cancel₀ hu]
    have hD3 := delta_const_one (C c⁻¹ * u) hw1 s
    rw [hwinv] at hD3
    have hXw : X * (C c⁻¹ * u) = C c⁻¹ * (X * u) := by ring
    rw [hXw, derivative_C_mul'] at hD3
    have hpow : (C c * u⁻¹) ^ (s + 2) = C (c ^ (s + 2)) * u⁻¹ ^ (s + 2) := by
      rw [mul_pow, map_pow]
    rw [hpow] at hD3
    have hC : c ^ (s + 2) * c⁻¹ = c ^ (s + 1) := by
      have hs : s + 2 = (s + 1) + 1 := by omega
      rw [hs, pow_succ, mul_assoc, mul_inv_cancel₀ hu, mul_one]
    have hcombine : (C (c ^ (s + 2)) * u⁻¹ ^ (s + 2)) * (C c⁻¹ * derivative (X * u))
        = C (c ^ (s + 1)) * (u⁻¹ ^ (s + 2) * derivative (X * u)) := by
      have hrw : (C (c ^ (s + 2)) * u⁻¹ ^ (s + 2)) * (C c⁻¹ * derivative (X * u))
          = (C (c ^ (s + 2)) * C c⁻¹) * (u⁻¹ ^ (s + 2) * derivative (X * u)) := by ring
      rw [hrw, ← map_mul, hC]
    rw [hcombine, coeff_C_mul] at hD3
    rcases mul_eq_zero.mp hD3 with hcon | hcon
    · exact absurd hcon (pow_ne_zero _ hu)
    · exact hcon

/-- Step B: if `g(0) ≠ 0`, `[t^n]b` is recovered from `b(h)` via the kernel `h'/gⁿ⁺¹`. -/
private theorem stepB {K : Type*} [Field K] (g b : PowerSeries K)
    (hg : constantCoeff g ≠ 0) (n : ℕ) :
    coeff n b
      = coeff n ((derivative (X * g) * g⁻¹ ^ (n + 1)) * b.subst (X * g)) := by
  have hh0 : constantCoeff (X * g) = 0 := by simp
  have hdelta : ∀ k ∈ Finset.range (n + 1),
      coeff n ((derivative (X * g) * g⁻¹ ^ (n + 1)) * (X * g) ^ k)
        = if k = n then 1 else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h1 : g⁻¹ ^ k * g ^ k = 1 := by
      rw [← mul_pow, PowerSeries.inv_mul_cancel _ hg, one_pow]
    have hG : g⁻¹ ^ (n + 1) * g ^ k = g⁻¹ ^ (n + 1 - k) := by
      have h2 : n + 1 = (n + 1 - k) + k := by omega
      nth_rewrite 1 [h2]
      rw [pow_add, mul_assoc, h1, mul_one]
    have hfactor : (derivative (X * g) * g⁻¹ ^ (n + 1)) * (X ^ k * g ^ k)
        = X ^ k * (g⁻¹ ^ (n + 1 - k) * derivative (X * g)) := by
      have e : (derivative (X * g) * g⁻¹ ^ (n + 1)) * (X ^ k * g ^ k)
          = X ^ k * derivative (X * g) * (g⁻¹ ^ (n + 1) * g ^ k) := by ring
      rw [e, hG]
      ring
    rw [mul_pow, hfactor, coeff_X_pow_mul', ite_eq_left (by omega : k ≤ n)]
    have hnk : n + 1 - k = (n - k) + 1 := by omega
    rw [hnk]
    have hdel := delta_general g hg (n - k)
    rw [hdel]
    by_cases hkn : k = n
    · subst hkn
      simp
    · have hne : n - k ≠ 0 := by omega
      rw [ite_eq_right hne, ite_eq_right hkn]
  rw [← MetaMathlibExt.riordan_array_sum_eq_coeff_subst _ _ b hh0 n]
  have hsum : (∑ k ∈ Finset.range (n + 1),
        coeff n ((derivative (X * g) * g⁻¹ ^ (n + 1)) * (X * g) ^ k) * coeff k b)
      = coeff n b := by
    trans ∑ k ∈ Finset.range (n + 1), (if k = n then coeff k b else 0)
    · apply Finset.sum_congr rfl
      intro k hk
      rw [hdelta k hk]
      by_cases hkn : k = n <;> simp [hkn]
    · simp
  exact hsum.symm

/-- Scaled vanishing for the ψ-residue, division-free. -/
private theorem psi_scaled {R : Type*} [CommRing R]
    (ψ : PowerSeries R) (s : ℕ) :
    ((s + 1 : ℕ) : R) * coeff (s + 1) (ψ ^ s * (ψ - X * derivative ψ)) = 0 := by
  have hexp : ψ ^ s * (ψ - X * derivative ψ)
      = ψ ^ (s + 1) - X * (ψ ^ s * derivative ψ) := by
    rw [pow_succ]
    ring
  have hder : derivative (ψ ^ (s + 1))
      = C ((s + 1 : ℕ) : R) * (ψ ^ s * derivative ψ) := by
    have h := PowerSeries.derivative_pow ψ (s + 1)
    rw [Nat.add_sub_cancel] at h
    have hC : ((s + 1 : ℕ) : PowerSeries R) = C ((s + 1 : ℕ) : R) :=
      (map_natCast _ _).symm
    rw [hC] at h
    linear_combination h
  have hcoeff : coeff s (derivative (ψ ^ (s + 1)))
      = ((s + 1 : ℕ) : R) * coeff (s + 1) (ψ ^ (s + 1)) := by
    rw [coeff_derivative]
    push_cast
    ring
  have hbridge : coeff s (derivative (ψ ^ (s + 1)))
      = ((s + 1 : ℕ) : R) * coeff s (ψ ^ s * derivative ψ) := by
    rw [hder, coeff_C_mul]
  rw [hexp, map_sub, coeff_succ_X_mul]
  linear_combination hbridge - hcoeff

/-- The universal ψ series. -/
private noncomputable def univPsi : PowerSeries (MvPolynomial ℕ ℤ) :=
  mk (fun i => MvPolynomial.X i)

/-- The unscaled ψ-vanishing over the universal domain. -/
private theorem psi_universal (s : ℕ) :
    coeff (s + 1) (univPsi ^ s * (univPsi - X * derivative univPsi)) = 0 := by
  have hscaled := psi_scaled univPsi s
  have hne : ((s + 1 : ℕ) : MvPolynomial ℕ ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
  have h0 : ((s + 1 : ℕ) : MvPolynomial ℕ ℤ) *
      coeff (s + 1) (univPsi ^ s * (univPsi - X * derivative univPsi))
      = ((s + 1 : ℕ) : MvPolynomial ℕ ℤ) * 0 := by rw [hscaled, mul_zero]
  exact mul_left_cancel₀ hne h0

/-- Vanishing of `[tˢ⁺¹](ψˢ(ψ-Xψ'))`, by transport. Needs no hypothesis on `ψ`. -/
private theorem psi_vanish {K : Type*} [Field K] (ψ : PowerSeries K) (s : ℕ) :
    coeff (s + 1) (ψ ^ s * (ψ - X * derivative ψ)) = 0 := by
  let e : MvPolynomial ℕ ℤ →+* K :=
    MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => coeff i ψ)
  have hmapU : PowerSeries.map e univPsi = ψ := by
    ext n
    have hcn : coeff n univPsi = MvPolynomial.X n := coeff_mk n _
    rw [coeff_map, hcn]
    change MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => coeff i ψ)
      (MvPolynomial.X n) = _
    rw [MvPolynomial.eval₂Hom_X']
  have hLHS : PowerSeries.map e (univPsi ^ s * (univPsi - X * derivative univPsi))
      = ψ ^ s * (ψ - X * derivative ψ) := by
    rw [map_mul, map_pow, map_sub, map_mul, map_X, map_derivative, hmapU]
  have hcongr := congrArg (coeff (s + 1)) hLHS
  rw [coeff_map, psi_universal, map_zero] at hcongr
  exact hcongr.symm

/-- φ-adic expansion: if `ψ(0) ≠ 0`, every series is a polynomial in `φ = Xψ⁻¹`
plus a remainder. -/
private theorem phi_adic_expand {K : Type*} [Field K] (ψ : PowerSeries K)
    (hψ : constantCoeff ψ ≠ 0) (W : PowerSeries K) (N : ℕ) :
    ∃ (w : ℕ → K) (R : PowerSeries K),
      W = (∑ j ∈ Finset.range N, C (w j) * (X * ψ⁻¹) ^ j)
        + (X * ψ⁻¹) ^ N * R := by
  induction N with
  | zero => exact ⟨fun _ => 0, W, by simp⟩
  | succ N ih =>
    obtain ⟨w, R, hW⟩ := ih
    have hUψ : ψ⁻¹ * ψ = 1 := PowerSeries.inv_mul_cancel ψ hψ
    have hS0 : constantCoeff (R - C (constantCoeff R)) = 0 := by
      rw [map_sub, constantCoeff_C, sub_self]
    obtain ⟨Q, hQ⟩ := X_dvd_iff.mpr hS0
    have hφQ : (X * ψ⁻¹) * (Q * ψ) = X * Q := by
      have e : (X * ψ⁻¹) * (Q * ψ) = (X * Q) * (ψ⁻¹ * ψ) := by ring
      rw [e, hUψ, mul_one]
    have hR : R = C (constantCoeff R) + (X * ψ⁻¹) * (Q * ψ) := by
      rw [hφQ, ← hQ]
      exact (add_sub_cancel _ _).symm
    refine ⟨Function.update w N (constantCoeff R), Q * ψ, ?_⟩
    have hsum : (∑ j ∈ Finset.range N,
          C (Function.update w N (constantCoeff R) j) * (X * ψ⁻¹) ^ j)
        = ∑ j ∈ Finset.range N, C (w j) * (X * ψ⁻¹) ^ j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Function.update_of_ne (by omega : j ≠ N)]
    rw [Finset.sum_range_succ, hsum, Function.update_self, hW]
    nth_rewrite 1 [hR]
    rw [mul_add, pow_succ]
    ring

/-- If `ψ(0) ≠ 0` and `φ = Xψ⁻¹`, then `ψ²φ' = ψ - Xψ'`. -/
private theorem phi_sq_deriv {K : Type*} [Field K] (ψ : PowerSeries K)
    (hψ : constantCoeff ψ ≠ 0) :
    ψ ^ 2 * derivative (X * ψ⁻¹) = ψ - X * derivative ψ := by
  have hUψ : ψ⁻¹ * ψ = 1 := PowerSeries.inv_mul_cancel ψ hψ
  have hφ' : derivative (X * ψ⁻¹) = ψ⁻¹ + X * derivative (ψ⁻¹) := by
    have hL := PowerSeries.derivative.leibniz X (ψ⁻¹)
    rw [PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one, add_comm] at hL
    exact hL
  have hU' : derivative (ψ⁻¹) = -((ψ⁻¹) ^ 2 * derivative ψ) := by
    rw [PowerSeries.derivative_inv', neg_mul]
  have hUψ2 : (ψ⁻¹) ^ 2 * ψ ^ 2 = 1 := by
    rw [← mul_pow, hUψ, one_pow]
  rw [hφ', hU']
  calc ψ ^ 2 * (ψ⁻¹ + X * -((ψ⁻¹) ^ 2 * derivative ψ))
      = ψ * (ψ⁻¹ * ψ) - X * derivative ψ * ((ψ⁻¹) ^ 2 * ψ ^ 2) := by ring
    _ = ψ - X * derivative ψ := by rw [hUψ, hUψ2, mul_one, mul_one]

/-- Residue formula for φ-adic coefficients below the expansion level. -/
private theorem phi_adic_coeff {K : Type*} [Field K] (ψ : PowerSeries K)
    (hψ : constantCoeff ψ ≠ 0) (W : PowerSeries K) (N j : ℕ) (hjN : j < N)
    (w : ℕ → K) (R : PowerSeries K)
    (hW : W = (∑ k ∈ Finset.range N, C (w k) * (X * ψ⁻¹) ^ k)
      + (X * ψ⁻¹) ^ N * R) :
    w j = coeff j (W * derivative (X * ψ⁻¹) * ψ ^ (j + 1)) := by
  have hUψ : ψ⁻¹ * ψ = 1 := PowerSeries.inv_mul_cancel ψ hψ
  have hψU : ψ * ψ⁻¹ = 1 := PowerSeries.mul_inv_cancel ψ hψ
  have hφ' : derivative (X * ψ⁻¹) = ψ⁻¹ + X * derivative (ψ⁻¹) := by
    have hL := PowerSeries.derivative.leibniz X (ψ⁻¹)
    rw [PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one, add_comm] at hL
    exact hL
  have hφ2 : ψ ^ 2 * derivative (X * ψ⁻¹) = ψ - X * derivative ψ :=
    phi_sq_deriv ψ hψ
  have hdiag : coeff 0 (ψ * derivative (X * ψ⁻¹)) = 1 := by
    have e : ψ * derivative (X * ψ⁻¹) = 1 + X * (ψ * derivative (ψ⁻¹)) := by
      rw [hφ']
      calc ψ * (ψ⁻¹ + X * derivative (ψ⁻¹))
          = ψ * ψ⁻¹ + X * (ψ * derivative (ψ⁻¹)) := by ring
        _ = 1 + X * (ψ * derivative (ψ⁻¹)) := by rw [hψU]
    rw [e, map_add, coeff_one, ite_eq_left rfl, coeff_zero_X_mul, add_zero]
  have hUψpow : ∀ k ≤ j, (ψ⁻¹) ^ k * ψ ^ (j + 1) = ψ ^ (j + 1 - k) := by
    intro k hk
    have h1 : (ψ⁻¹) ^ k * ψ ^ k = 1 := by
      rw [← mul_pow, hUψ, one_pow]
    have h2 : j + 1 = (j + 1 - k) + k := by omega
    nth_rewrite 1 [h2]
    rw [pow_add]
    have e : (ψ⁻¹) ^ k * (ψ ^ (j + 1 - k) * ψ ^ k)
        = ψ ^ (j + 1 - k) * ((ψ⁻¹) ^ k * ψ ^ k) := by ring
    rw [e, h1, mul_one]
  have hterm : ∀ k ∈ Finset.range N,
      coeff j (C (w k) * (X * ψ⁻¹) ^ k * derivative (X * ψ⁻¹) * ψ ^ (j + 1))
        = w k * (if k = j then 1 else 0) := by
    intro k hk
    by_cases hkj : k = j
    · rw [hkj]
      have hrew : C (w j) * (X * ψ⁻¹) ^ j * derivative (X * ψ⁻¹) * ψ ^ (j + 1)
          = C (w j) * (X ^ j * (ψ ^ (j + 1 - j) * derivative (X * ψ⁻¹))) := by
        have e2 : (ψ⁻¹) ^ j * ψ ^ (j + 1) = ψ ^ (j + 1 - j) :=
          hUψpow j (by omega)
        have key : C (w j) * (X * ψ⁻¹) ^ j * derivative (X * ψ⁻¹) * ψ ^ (j + 1)
            = C (w j) * X ^ j * ((ψ⁻¹) ^ j * ψ ^ (j + 1))
              * derivative (X * ψ⁻¹) := by
          rw [mul_pow]; ring
        rw [key, e2]
        ring
      rw [hrew, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by omega : j ≤ j),
        Nat.sub_self, show j + 1 - j = 1 by omega, pow_one, hdiag]
      simp
    · by_cases hlt : k < j
      · have hkle : k ≤ j := by omega
        have hrew : C (w k) * (X * ψ⁻¹) ^ k * derivative (X * ψ⁻¹) * ψ ^ (j + 1)
            = C (w k) * (X ^ k * (ψ ^ (j + 1 - k) * derivative (X * ψ⁻¹))) := by
          have e2 : (ψ⁻¹) ^ k * ψ ^ (j + 1) = ψ ^ (j + 1 - k) := hUψpow k hkle
          have key : C (w k) * (X * ψ⁻¹) ^ k * derivative (X * ψ⁻¹) * ψ ^ (j + 1)
              = C (w k) * X ^ k * ((ψ⁻¹) ^ k * ψ ^ (j + 1))
                * derivative (X * ψ⁻¹) := by
            rw [mul_pow]; ring
          rw [key, e2]
          ring
        rw [hrew, coeff_C_mul, coeff_X_pow_mul', ite_eq_left hkle]
        have hexp : j + 1 - k = (j - k - 1) + 2 := by omega
        have hvan : coeff (j - k) (ψ ^ (j + 1 - k) * derivative (X * ψ⁻¹)) = 0 := by
          rw [hexp, pow_add]
          have e : ψ ^ (j - k - 1) * ψ ^ 2 * derivative (X * ψ⁻¹)
              = ψ ^ (j - k - 1) * (ψ ^ 2 * derivative (X * ψ⁻¹)) := by ring
          rw [e, hφ2]
          have hs : j - k = (j - k - 1) + 1 := by omega
          nth_rewrite 1 [hs]
          exact psi_vanish ψ (j - k - 1)
        rw [hvan, mul_zero]
        simp [hkj]
      · have hkgt : j < k := by omega
        have e : C (w k) * (X * ψ⁻¹) ^ k * derivative (X * ψ⁻¹) * ψ ^ (j + 1)
            = C (w k) * (X ^ k * ((ψ⁻¹) ^ k * derivative (X * ψ⁻¹) * ψ ^ (j + 1))) := by
          rw [mul_pow]; ring
        rw [e, coeff_C_mul]
        have hz : coeff j (X ^ k * ((ψ⁻¹) ^ k * derivative (X * ψ⁻¹) * ψ ^ (j + 1)))
            = 0 := by
          rw [coeff_X_pow_mul', ite_eq_right (by omega : ¬ k ≤ j)]
        rw [hz, mul_zero]
        simp [hkj]
  have hrem : coeff j ((X * ψ⁻¹) ^ N * R * derivative (X * ψ⁻¹) * ψ ^ (j + 1))
      = 0 := by
    have e : (X * ψ⁻¹) ^ N * R * derivative (X * ψ⁻¹) * ψ ^ (j + 1)
        = X ^ N * (((ψ⁻¹) ^ N * R) * derivative (X * ψ⁻¹) * ψ ^ (j + 1)) := by
      rw [mul_pow]; ring
    rw [e, coeff_X_pow_mul', ite_eq_right (by omega : ¬ N ≤ j)]
  have hexpand : W * derivative (X * ψ⁻¹) * ψ ^ (j + 1)
      = (∑ k ∈ Finset.range N, C (w k) * (X * ψ⁻¹) ^ k * derivative (X * ψ⁻¹)
          * ψ ^ (j + 1))
        + (X * ψ⁻¹) ^ N * R * derivative (X * ψ⁻¹) * ψ ^ (j + 1) := by
    rw [hW, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
  rw [hexpand, map_add, map_sum, hrem, add_zero]
  trans ∑ k ∈ Finset.range N, w k * (if k = j then 1 else 0)
  · simp [Finset.mem_range, hjN]
  · apply Finset.sum_congr rfl
    intro k hk
    exact (hterm k hk).symm

/-- Diagonal identity: substituting `φ` into the diagonal series. -/
private theorem diag_subst {K : Type*} [Field K] (ψ J : PowerSeries K)
    (hψ : constantCoeff ψ ≠ 0) :
    subst (X * ψ⁻¹) (mk (fun i => coeff i (J * ψ ^ i)))
      = J * ψ * (ψ - X * derivative ψ)⁻¹ := by
  have hφ0 : constantCoeff (X * ψ⁻¹) = 0 := by simp
  have hψX : constantCoeff (ψ - X * derivative ψ) ≠ 0 := by
    have e : constantCoeff (ψ - X * derivative ψ) = constantCoeff ψ := by
      rw [map_sub, map_mul, constantCoeff_X, zero_mul, sub_zero]
    rw [e]; exact hψ
  have hWφ : J * ψ * (ψ - X * derivative ψ)⁻¹ * derivative (X * ψ⁻¹) * ψ = J := by
    have hφ2 := phi_sq_deriv ψ hψ
    have hinv : (ψ - X * derivative ψ)⁻¹ * (ψ - X * derivative ψ) = 1 :=
      PowerSeries.inv_mul_cancel _ hψX
    have e : J * ψ * (ψ - X * derivative ψ)⁻¹ * derivative (X * ψ⁻¹) * ψ
        = J * ((ψ - X * derivative ψ)⁻¹ * (ψ ^ 2 * derivative (X * ψ⁻¹))) := by
      ring
    rw [e, hφ2, hinv, mul_one]
  have hWj : ∀ j, J * ψ * (ψ - X * derivative ψ)⁻¹ * derivative (X * ψ⁻¹)
      * ψ ^ (j + 1) = J * ψ ^ j := by
    intro j
    have e : J * ψ * (ψ - X * derivative ψ)⁻¹ * derivative (X * ψ⁻¹) * ψ ^ (j + 1)
        = (J * ψ * (ψ - X * derivative ψ)⁻¹ * derivative (X * ψ⁻¹) * ψ) * ψ ^ j := by
      rw [pow_succ]; ring
    rw [e, hWφ]
  have hsubst : ∀ m, coeff m (subst (X * ψ⁻¹) (mk (fun i => coeff i (J * ψ ^ i))))
      = ∑ i ∈ Finset.range (m + 1),
        coeff i (J * ψ ^ i) * coeff m ((X * ψ⁻¹) ^ i) := by
    intro m
    have h := MetaMathlibExt.riordan_array_sum_eq_coeff_subst 1 (X * ψ⁻¹)
      (mk fun i => coeff i (J * ψ ^ i)) hφ0 m
    simp only [one_mul, coeff_mk] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
  apply PowerSeries.ext
  intro m
  obtain ⟨w, R, hW⟩ :=
    phi_adic_expand ψ hψ (J * ψ * (ψ - X * derivative ψ)⁻¹) (m + 1)
  have hWm : coeff m (J * ψ * (ψ - X * derivative ψ)⁻¹)
      = ∑ j ∈ Finset.range (m + 1), w j * coeff m ((X * ψ⁻¹) ^ j) := by
    rw [hW, map_add, map_sum]
    have hrem : coeff m ((X * ψ⁻¹) ^ (m + 1) * R) = 0 := by
      have e : (X * ψ⁻¹) ^ (m + 1) * R
          = X ^ (m + 1) * ((ψ⁻¹) ^ (m + 1) * R) := by
        rw [mul_pow]; ring
      rw [e, coeff_X_pow_mul', ite_eq_right (by omega : ¬ m + 1 ≤ m)]
    rw [hrem, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [coeff_C_mul]
  rw [hsubst m, hWm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hwj := phi_adic_coeff ψ hψ _ (m + 1) j (by omega) w R hW
  rw [hWj j] at hwj
  rw [hwj]

/-- Splitting the inverse of `fψᵏ⁺¹`. -/
private theorem inv_f_mul_psi_pow {K : Type*} [Field K] (f ψ : PowerSeries K) (k : ℕ) :
    (f * ψ ^ (k + 1))⁻¹ = f⁻¹ * (ψ⁻¹) ^ (k + 1) := by
  rw [PowerSeries.mul_inv_rev, ← PowerSeries.inv_pow, mul_comm]

/-- The ψ-kernel cancels the diagonal value. -/
private theorem Hker_mul_diag {K : Type*} [Field K] (f ψ J : PowerSeries K)
    (hψ : constantCoeff ψ ≠ 0) :
    ((ψ - X * derivative ψ) * f⁻¹ * ψ⁻¹)
      * (J * ψ * (ψ - X * derivative ψ)⁻¹) = J * f⁻¹ := by
  have hψX : constantCoeff (ψ - X * derivative ψ) ≠ 0 := by
    have e : constantCoeff (ψ - X * derivative ψ) = constantCoeff ψ := by
      rw [map_sub, map_mul, constantCoeff_X, zero_mul, sub_zero]
    rw [e]; exact hψ
  have e1 : (ψ - X * derivative ψ) * (ψ - X * derivative ψ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hψX
  have e3 : ψ⁻¹ * ψ = 1 := PowerSeries.inv_mul_cancel _ hψ
  have e : ((ψ - X * derivative ψ) * f⁻¹ * ψ⁻¹)
        * (J * ψ * (ψ - X * derivative ψ)⁻¹)
      = (J * f⁻¹) * (((ψ - X * derivative ψ) * (ψ - X * derivative ψ)⁻¹)
        * (ψ⁻¹ * ψ)) := by ring
  rw [e, e1, e3]
  simp

/-- Main proof, with `h` and `a` unfolded. -/
private theorem main_proof {K : Type*} [Field K] (f ψ g b : PowerSeries K)
    (hf : constantCoeff f ≠ 0) (hψ : constantCoeff ψ ≠ 0)
    (hg : constantCoeff g ≠ 0) (n : ℕ) :
    coeff n b = ∑ k ∈ Finset.range (n + 1),
      coeff (n - k) ((ψ - X * derivative ψ) * derivative (X * g)
        * (f * ψ ^ (k + 1))⁻¹ * g⁻¹ ^ (n + 1))
      * coeff k (f * ψ ^ k * b.subst (X * g)) := by
  have hφ0 : constantCoeff (X * ψ⁻¹) = 0 := by simp
  have hB := stepB g b hg n
  rw [hB]
  have hker : ∀ k, (ψ - X * derivative ψ) * derivative (X * g)
        * (f * ψ ^ (k + 1))⁻¹ * g⁻¹ ^ (n + 1)
      = (((ψ - X * derivative ψ) * f⁻¹ * ψ⁻¹)
          * (derivative (X * g) * g⁻¹ ^ (n + 1))) * (ψ⁻¹) ^ k := by
    intro k
    rw [inv_f_mul_psi_pow f ψ k, pow_succ']
    ring
  have hshift : ∀ k ∈ Finset.range (n + 1),
      coeff (n - k) ((ψ - X * derivative ψ) * derivative (X * g)
        * (f * ψ ^ (k + 1))⁻¹ * g⁻¹ ^ (n + 1))
      = coeff n ((((ψ - X * derivative ψ) * f⁻¹ * ψ⁻¹)
        * (derivative (X * g) * g⁻¹ ^ (n + 1))) * (X * ψ⁻¹) ^ k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hkle : k ≤ n := by omega
    rw [hker k]
    have e : (((ψ - X * derivative ψ) * f⁻¹ * ψ⁻¹)
          * (derivative (X * g) * g⁻¹ ^ (n + 1))) * (X * ψ⁻¹) ^ k
        = X ^ k * ((((ψ - X * derivative ψ) * f⁻¹ * ψ⁻¹)
          * (derivative (X * g) * g⁻¹ ^ (n + 1))) * (ψ⁻¹) ^ k) := by
      rw [mul_pow]; ring
    rw [e, coeff_X_pow_mul', ite_eq_left hkle]
  have hD : ∀ k, coeff k (f * ψ ^ k * b.subst (X * g))
      = coeff k (mk (fun i => coeff i ((f * b.subst (X * g)) * ψ ^ i))) := by
    intro k
    rw [coeff_mk]
    congr 1
    ring
  have hR := MetaMathlibExt.riordan_array_sum_eq_coeff_subst
    (((ψ - X * derivative ψ) * f⁻¹ * ψ⁻¹) * (derivative (X * g) * g⁻¹ ^ (n + 1)))
    (X * ψ⁻¹)
    (mk (fun i => coeff i ((f * b.subst (X * g)) * ψ ^ i))) hφ0 n
  have hdiag := diag_subst ψ (f * b.subst (X * g)) hψ
  rw [hdiag] at hR
  have hHW : (((ψ - X * derivative ψ) * f⁻¹ * ψ⁻¹)
      * (derivative (X * g) * g⁻¹ ^ (n + 1)))
      * ((f * b.subst (X * g)) * ψ * (ψ - X * derivative ψ)⁻¹)
      = (derivative (X * g) * g⁻¹ ^ (n + 1)) * b.subst (X * g) := by
    have h1 := Hker_mul_diag f ψ (f * b.subst (X * g)) hψ
    have e : (((ψ - X * derivative ψ) * f⁻¹ * ψ⁻¹)
          * (derivative (X * g) * g⁻¹ ^ (n + 1)))
          * ((f * b.subst (X * g)) * ψ * (ψ - X * derivative ψ)⁻¹)
        = (derivative (X * g) * g⁻¹ ^ (n + 1))
          * (((ψ - X * derivative ψ) * f⁻¹ * ψ⁻¹)
            * ((f * b.subst (X * g)) * ψ * (ψ - X * derivative ψ)⁻¹)) := by
      ring
    rw [e, h1]
    have hff : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hf
    have e2 : (f * b.subst (X * g)) * f⁻¹ = b.subst (X * g) := by
      calc (f * b.subst (X * g)) * f⁻¹
          = b.subst (X * g) * (f * f⁻¹) := by ring
        _ = b.subst (X * g) := by rw [hff, mul_one]
    rw [e2]
  rw [hHW] at hR
  rw [← hR]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hshift k hk, hD k]

/-- **Inversion of an implicit Riordan array sum.** Write $[t^m]F$ for the coefficient of $t^m$
in a power series $F$ and $F'$ for its formal derivative. Let $K$ be a field and let $f$,
$\psi$, $g$, $b$ be power series over $K$ with $f(0) \ne 0$, $\psi(0) \ne 0$ and $g(0) \ne 0$.
Put $h(t) = t\,g(t)$ and, for $m \in \mathbb{N}$, $a_m = [t^m]\,f(t)\,\psi(t)^m\,b(h(t))$. Then
for every $n \in \mathbb{N}$,

$$[t^n]\,b = \sum_{k=0}^{n} \left([t^{n-k}]\,
\frac{(\psi - t\psi')\,h'}{f\,\psi^{k+1}\,g^{n+1}}\right) a_k.$$

The paper writes the factor $1/g^{n+1}$ as $t^{n+1}/h(t)^{n+1}$ and does not state the
hypothesis $f(0) \ne 0$, which $1/f$ needs.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Theorem 47 (`jis-2025-25.3.5-thm-47`). -/
public theorem implicit_riordan_sum_inverse {K : Type*} [Field K]
    (f ψ g b : PowerSeries K) (hf : constantCoeff f ≠ 0) (hψ : constantCoeff ψ ≠ 0)
    (hg : constantCoeff g ≠ 0) (n : ℕ) :
    let h := X * g
    let a : ℕ → K := fun m => coeff m (f * ψ ^ m * b.subst h)
    coeff n b = ∑ k ∈ Finset.range (n + 1),
      coeff (n - k) ((ψ - X * derivative ψ) * derivative h * (f * ψ ^ (k + 1))⁻¹ *
        g⁻¹ ^ (n + 1)) * a k := by
  intro h a
  exact main_proof f ψ g b hf hψ hg n

end MetaMathlibExt
