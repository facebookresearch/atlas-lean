/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Stationarity of breathing power at fixed oxygen uptake

For sinusoidal ventilation with tracheal velocity `u₀(t) = A sin(2πt/T)`, the mechanical
power of breathing `ventilationPower` is, for nonzero period `T` and compliance `C`, the
sum of the elastic power (with passive expiration) and the viscous power. For positive
tracheal area `S₀`, resistance `R` and compliance `C`, along a positive amplitude function
`A` of the period that is differentiable on an open interval of positive periods, its
derivative is `A(T) * R * S₀^2 * G(T)` where `G` is the `stationarityFunction`, so the
constrained critical periods are exactly the zeros of `G`. Keeping the amplitude function
fixed, the stationarity function and the critical periods depend on the airway resistance
`R` and the compliance `C`, among positive `R`, `C`, only through the product `R * C`.

## References

* F. Noël and B. Mauroy, "Interplay Between Optimal Ventilation and Gas Transport in a
  Model of the Human Lung", Frontiers in Physiology 10 (2019), 488, Section 2.6,
  Equation (5), https://doi.org/10.3389/fphys.2019.00488.
-/

@[expose] public section

namespace WantedExt.Biology.VentilationPowerStationarityWanted

/-- The mechanical power of breathing, `P(A, T) = A² S₀² T / (2 π² C) · (1 + π² R C / T)`, for
tracheal velocity `u₀(t) = A sin(2πt/T)` with amplitude `A`, period `T`, tracheal area `S₀`, airway
resistance `R` and compliance `C`: elastic power `A² S₀² T / (2 π² C)` with passive expiration plus
viscous power `R A² S₀² / 2`. Noël and Mauroy (2019), Equation (5), define it for positive `A`, `T`,
`S₀`, `R` and `C`. Here every parameter is a real number, and a quotient with zero denominator is
read as `0`, so `P = 0` when `T = 0` or `C = 0`.

Source: F. Noël and B. Mauroy, "Interplay Between Optimal Ventilation and Gas Transport in a Model
of the Human Lung", Frontiers in Physiology 10 (2019), 488,
https://doi.org/10.3389/fphys.2019.00488, Section 2.6, Equation (5). -/
noncomputable def ventilationPower (A T S₀ R C : ℝ) : ℝ :=
  A ^ 2 * S₀ ^ 2 * T / (2 * Real.pi ^ 2 * C) * (1 + Real.pi ^ 2 * R * C / T)

/-- The stationarity function `G(T) = A′(T) (1 + T / (π² R C)) + A(T) / (2 π² R C)` for an amplitude
function `A` of the period. Noël and Mauroy (2019), Section 2.6, define `G` for a differentiable
amplitude function and `R, C > 0`. Here `A′(T)` is read as `0` where `A` is not differentiable, and
a quotient with zero denominator as `0`, so `G(T) = A′(T)` when `R C = 0`.

Source: F. Noël and B. Mauroy, "Interplay Between Optimal Ventilation and Gas Transport in a Model
of the Human Lung", Frontiers in Physiology 10 (2019), 488,
https://doi.org/10.3389/fphys.2019.00488, Section 2.6. -/
noncomputable def stationarityFunction (A : ℝ → ℝ) (R C T : ℝ) : ℝ :=
  deriv A T * (1 + T / (Real.pi ^ 2 * R * C)) + A T / (2 * Real.pi ^ 2 * R * C)

/-- For nonzero period `t` and compliance `C`, the factored power `ventilationPower` equals the
sum of the elastic term and the viscous term. -/
private theorem power_eq_sum (aval t S₀ R C : ℝ) (ht : t ≠ 0) (hC : C ≠ 0) :
    ventilationPower aval t S₀ R C =
      aval ^ 2 * S₀ ^ 2 * t / (2 * Real.pi ^ 2 * C) +
        R * aval ^ 2 * S₀ ^ 2 / 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold ventilationPower
  field_simp

/-- For nonzero resistance `R` and compliance `C`, the elastic-plus-viscous sum along an
amplitude function differentiable at `T` has derivative `A T * R * S₀^2 * G(T)`, by the power,
product, scalar-multiple and sum rules for `HasDerivAt`. -/
private theorem hasDerivAt_sum (A : ℝ → ℝ) (S₀ R C T : ℝ)
    (hR : R ≠ 0) (hC : C ≠ 0) (hA : HasDerivAt A (deriv A T) T) :
    HasDerivAt (fun t => (A t) ^ 2 * S₀ ^ 2 * t / (2 * Real.pi ^ 2 * C) +
        R * (A t) ^ 2 * S₀ ^ 2 / 2)
      (A T * R * S₀ ^ 2 * stationarityFunction A R C T) T := by
  have hB : HasDerivAt (fun t => (A t) ^ 2) (2 * A T * deriv A T) T := by
    have h := hA.fun_pow 2
    simpa using h
  have hE : HasDerivAt (fun t => (A t) ^ 2 * S₀ ^ 2 * t / (2 * Real.pi ^ 2 * C))
      ((2 * A T * deriv A T * S₀ ^ 2 * T + (A T) ^ 2 * S₀ ^ 2) /
        (2 * Real.pi ^ 2 * C)) T := by
    have h2 := (hB.mul_const (S₀ ^ 2)).fun_mul (hasDerivAt_id T)
    have h3 := h2.div_const (2 * Real.pi ^ 2 * C)
    simpa using h3
  have hV : HasDerivAt (fun t => R * (A t) ^ 2 * S₀ ^ 2 / 2)
      (R * (2 * A T * deriv A T) * S₀ ^ 2 / 2) T := by
    have h2 := (hB.const_mul R).mul_const (S₀ ^ 2)
    have h3 := h2.div_const (2 : ℝ)
    simpa using h3
  have hval : (2 * A T * deriv A T * S₀ ^ 2 * T + (A T) ^ 2 * S₀ ^ 2) /
        (2 * Real.pi ^ 2 * C) + R * (2 * A T * deriv A T) * S₀ ^ 2 / 2 =
      A T * R * S₀ ^ 2 * stationarityFunction A R C T := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    unfold stationarityFunction
    field_simp
    ring
  have hsum := hE.fun_add hV
  simpa only [hval] using hsum

/-- **Stationarity at fixed oxygen uptake.** For positive tracheal area, resistance and
compliance, and a positive amplitude function differentiable on an open interval of positive
periods, breathing power is the sum of elastic power (with passive expiration) and viscous
power `R * A(T)^2 * S₀^2 / 2`. Its derivative along the amplitude function is
`A(T) * R * S₀^2 * G(T)`, so its critical periods are exactly the zeros of `G`.
Keeping the amplitude function fixed, equal products of resistance and compliance give the
same stationarity function and the same critical periods.

The existence and differentiability of the amplitude function selected by the fixed oxygen
uptake constraint are assumed. This states a stationarity condition; it asserts neither the
existence of a minimizing period nor that a critical period is a minimum.

Source: F. Noël and B. Mauroy, "Interplay Between Optimal Ventilation and Gas Transport in a
Model of the Human Lung", Frontiers in Physiology 10 (2019), 488, Section 2.6, Equation (5),
https://doi.org/10.3389/fphys.2019.00488. The viscous power is the value in Equation (5). -/
public theorem ventilationPower_stationarity (A : ℝ → ℝ) (a b S₀ R C : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hS₀ : 0 < S₀) (hR : 0 < R) (hC : 0 < C)
    (hA_pos : ∀ T ∈ Set.Ioo a b, 0 < A T)
    (hA_diff : DifferentiableOn ℝ A (Set.Ioo a b)) :
    ∀ T ∈ Set.Ioo a b,
      (ventilationPower (A T) T S₀ R C =
        (A T) ^ 2 * S₀ ^ 2 * T / (2 * Real.pi ^ 2 * C) +
          R * (A T) ^ 2 * S₀ ^ 2 / 2) ∧
      HasDerivAt (fun t => ventilationPower (A t) t S₀ R C)
        (A T * R * S₀ ^ 2 * stationarityFunction A R C T) T ∧
      (deriv (fun t => ventilationPower (A t) t S₀ R C) T = 0 ↔
        stationarityFunction A R C T = 0) ∧
      (∀ R' C' : ℝ, 0 < R' → 0 < C' → R' * C' = R * C →
        stationarityFunction A R' C' T = stationarityFunction A R C T ∧
          (deriv (fun t => ventilationPower (A t) t S₀ R' C') T = 0 ↔
            deriv (fun t => ventilationPower (A t) t S₀ R C) T = 0)) := by
  have _ := hab
  intro T hTmem
  obtain ⟨hlo, hhi⟩ := hTmem
  have hTpos : 0 < T := lt_of_le_of_lt ha hlo
  have hTne : T ≠ 0 := ne_of_gt hTpos
  have hRne : R ≠ 0 := ne_of_gt hR
  have hCne : C ≠ 0 := ne_of_gt hC
  have hSne : S₀ ≠ 0 := ne_of_gt hS₀
  have hTmem' : T ∈ Set.Ioo a b := ⟨hlo, hhi⟩
  have hAT : 0 < A T := hA_pos T hTmem'
  have hATne : A T ≠ 0 := ne_of_gt hAT
  have hnhds : Set.Ioo a b ∈ nhds T := isOpen_Ioo.mem_nhds hTmem'
  have hAdiff : DifferentiableAt ℝ A T := hA_diff.differentiableAt hnhds
  have hAderiv : HasDerivAt A (deriv A T) T := hAdiff.hasDerivAt
  have hpow : ventilationPower (A T) T S₀ R C =
      (A T) ^ 2 * S₀ ^ 2 * T / (2 * Real.pi ^ 2 * C) +
        R * (A T) ^ 2 * S₀ ^ 2 / 2 :=
    power_eq_sum _ _ _ _ _ hTne hCne
  have hsum : HasDerivAt (fun t => (A t) ^ 2 * S₀ ^ 2 * t / (2 * Real.pi ^ 2 * C) +
      R * (A t) ^ 2 * S₀ ^ 2 / 2)
      (A T * R * S₀ ^ 2 * stationarityFunction A R C T) T :=
    hasDerivAt_sum _ _ _ _ _ hRne hCne hAderiv
  have heq : Filter.EventuallyEq (nhds T) (fun t => ventilationPower (A t) t S₀ R C)
      (fun t => (A t) ^ 2 * S₀ ^ 2 * t / (2 * Real.pi ^ 2 * C) +
        R * (A t) ^ 2 * S₀ ^ 2 / 2) := by
    filter_upwards [hnhds] with t ht
    obtain ⟨htlo, _⟩ := ht
    exact power_eq_sum _ _ _ _ _ (ne_of_gt (lt_of_le_of_lt ha htlo)) hCne
  have h2 : HasDerivAt (fun t => ventilationPower (A t) t S₀ R C)
      (A T * R * S₀ ^ 2 * stationarityFunction A R C T) T :=
    hsum.congr_of_eventuallyEq heq
  have hder : deriv (fun t => ventilationPower (A t) t S₀ R C) T =
      A T * R * S₀ ^ 2 * stationarityFunction A R C T := h2.deriv
  have hfac : A T * R * S₀ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hATne hRne) (pow_ne_zero 2 hSne)
  refine ⟨hpow, h2, ?_, ?_⟩
  · rw [hder, mul_eq_zero]
    exact ⟨fun h => h.resolve_left hfac, fun h => Or.inr h⟩
  · intro R' C' hR' hC' hRC
    have hR'ne : R' ≠ 0 := ne_of_gt hR'
    have hC'ne : C' ≠ 0 := ne_of_gt hC'
    have e1 : Real.pi ^ 2 * R' * C' = Real.pi ^ 2 * R * C :=
      calc Real.pi ^ 2 * R' * C' = Real.pi ^ 2 * (R' * C') := by ring
        _ = Real.pi ^ 2 * (R * C) := by rw [hRC]
        _ = Real.pi ^ 2 * R * C := by ring
    have e2 : 2 * Real.pi ^ 2 * R' * C' = 2 * Real.pi ^ 2 * R * C :=
      calc (2 * Real.pi ^ 2 * R' * C') = (2 * Real.pi ^ 2) * (R' * C') := by ring
        _ = (2 * Real.pi ^ 2) * (R * C) := by rw [hRC]
        _ = 2 * Real.pi ^ 2 * R * C := by ring
    have hG : stationarityFunction A R' C' T = stationarityFunction A R C T := by
      unfold stationarityFunction
      rw [e1, e2]
    have hsum' : HasDerivAt (fun t => (A t) ^ 2 * S₀ ^ 2 * t / (2 * Real.pi ^ 2 * C') +
        R' * (A t) ^ 2 * S₀ ^ 2 / 2)
        (A T * R' * S₀ ^ 2 * stationarityFunction A R' C' T) T :=
      hasDerivAt_sum _ _ _ _ _ hR'ne hC'ne hAderiv
    have heq' : Filter.EventuallyEq (nhds T) (fun t => ventilationPower (A t) t S₀ R' C')
        (fun t => (A t) ^ 2 * S₀ ^ 2 * t / (2 * Real.pi ^ 2 * C') +
          R' * (A t) ^ 2 * S₀ ^ 2 / 2) := by
      filter_upwards [hnhds] with t ht
      obtain ⟨htlo, _⟩ := ht
      exact power_eq_sum _ _ _ _ _ (ne_of_gt (lt_of_le_of_lt ha htlo)) hC'ne
    have h2' : HasDerivAt (fun t => ventilationPower (A t) t S₀ R' C')
        (A T * R' * S₀ ^ 2 * stationarityFunction A R' C' T) T :=
      hsum'.congr_of_eventuallyEq heq'
    have hder' : deriv (fun t => ventilationPower (A t) t S₀ R' C') T =
        A T * R' * S₀ ^ 2 * stationarityFunction A R' C' T := h2'.deriv
    have hfac' : A T * R' * S₀ ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hATne hR'ne) (pow_ne_zero 2 hSne)
    have liff : A T * R' * S₀ ^ 2 * stationarityFunction A R C T = 0 ↔
        stationarityFunction A R C T = 0 := by
      rw [mul_eq_zero]
      exact ⟨fun h => h.resolve_left hfac', fun h => Or.inr h⟩
    have riff : A T * R * S₀ ^ 2 * stationarityFunction A R C T = 0 ↔
        stationarityFunction A R C T = 0 := by
      rw [mul_eq_zero]
      exact ⟨fun h => h.resolve_left hfac, fun h => Or.inr h⟩
    refine ⟨hG, ?_⟩
    rw [hder', hder, hG, liff, riff]

end WantedExt.Biology.VentilationPowerStationarityWanted
