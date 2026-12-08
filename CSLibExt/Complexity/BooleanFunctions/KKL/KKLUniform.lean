/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.KKL.BourgainPerCoord

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Probability.Hypercontractivity.RhoOptimiseEngine

/-!
# The KKL inequality on the uniform cube with constant 2

Integrating the capped per-coordinate hypercontractive estimate (`bph_capped_hc`) over the noise
parameter, with `ρ² = 1 - u` and `u ∈ [0, 1]`, gives
`4 · ∑_{S ≠ ∅} f̂(S)² ≤ (∫₀¹ δ^{u/(2-u)} du) · ∑_S 4 |S| f̂(S)²` with `δ = maxₑ Infₑ(1_A)`.
Since `∫₀¹ δ^{u/(2-u)} du ≤ 2 / log (1/δ)`, this is
`2 · Var(1_A) · log (1 / δ) ≤ ∑ₑ Infₑ(1_A)`: the KKL inequality for the uniform measure with
constant `2` (`cro2_rhoOptimise`).

## Main results

* `StatMech.Probability.cro2_integral_lhs`: `∫₀¹ ∑_S 4 |S| (1-u)^{|S|-1} c_S du =
  4 ∑_{S ≠ ∅} c_S`.
* `StatMech.Probability.cro2_integral_rhs_le`: `∫₀¹ δ^{u/(2-u)} du ≤ 2 / log (1/δ)` for
  `0 < δ < 1`.
* `StatMech.Probability.cro2_rhoOptimise`: `bph_RhoOptimise 2`.

## References

* D. Falik, A. Samorodnitsky, *Edge-isoperimetric inequalities and influences*, Combin. Probab.
  Comput. 16 (2007).
* R. Rossignol, *Threshold for monotone symmetric properties through a logarithmic Sobolev
  inequality*, Ann. Probab. 34 (2006).
-/

@[expose] public section

open scoped BigOperators
open Finset
open Real Filter Topology
open intervalIntegral MeasureTheory

namespace StatMech.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `∫_a^b exp (c x) dx = (exp (c b) - exp (c a)) / c` for `c ≠ 0`. -/
theorem cro2_integral_exp_mul (c : ℝ) (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, Real.exp (c * x) = (Real.exp (c * b) - Real.exp (c * a)) / c :=
  roe_integral_exp_mul c hc a b

/-- `∫₀¹ exp (-(t/2) u) du ≤ 2 / t` for `t > 0`. -/
theorem cro2_integral_exp_le (t : ℝ) (ht : 0 < t) :
    (∫ u in (0 : ℝ)..1, Real.exp (-(t / 2) * u)) ≤ 2 / t :=
  roe_integral_exp_le t ht

/-- `∫₀¹ (1 - u)^n du = 1 / (n + 1)`. -/
theorem cro2_integral_one_sub_pow (n : ℕ) :
    ∫ u in (0 : ℝ)..1, (1 - u) ^ n = 1 / (n + 1) :=
  roe_integral_one_sub_pow n

omit [Fintype ι] [DecidableEq ι] in
theorem cro2_summand_intervalIntegrable (cf : Finset ι → ℝ) (S : Finset ι) :
    IntervalIntegrable (fun u => 4 * (S.card : ℝ) * (1 - u) ^ (S.card - 1) * cf S)
      MeasureTheory.volume 0 1 := by
  apply Continuous.intervalIntegrable
  fun_prop

omit [Fintype ι] in
theorem cro2_integral_summand (cf : Finset ι → ℝ) (S : Finset ι) :
    (∫ u in (0 : ℝ)..1, 4 * (S.card : ℝ) * (1 - u) ^ (S.card - 1) * cf S)
      = (if S = ∅ then 0 else 4 * cf S) := by
  have h := roe_integral_summand (fun S : Finset ι => S.card) (fun S => 4 * cf S) S
  simp only [Finset.card_eq_zero] at h
  rw [← h]
  congr 1; funext u; ring

/-- Integrating the damped total-influence weights over the noise parameter: `∫₀¹ ∑_S 4 |S|
  (1-u)^{|S|-1} c_S du = 4 ∑_{S ≠ ∅} c_S`. -/
theorem cro2_integral_lhs (cf : Finset ι → ℝ) :
    (∫ u in (0 : ℝ)..1, ∑ S : Finset ι, 4 * (S.card : ℝ) * (1 - u) ^ (S.card - 1) * cf S)
      = 4 * ∑ S ∈ (univ.erase (∅ : Finset ι)), cf S := by
  have h := roe_integral_lhs (fun S : Finset ι => S.card) (fun S => 4 * cf S)
  simp only [roe_lhs, roe_V] at h
  simp only [ne_eq, Finset.card_eq_zero, Finset.filter_ne'] at h
  rw [Finset.mul_sum, ← h]
  congr 1; funext u; apply Finset.sum_congr rfl; intro S _; ring

theorem cro2_rpow_integrable (δ : ℝ) (hδ0 : 0 < δ) :
    IntervalIntegrable (fun u => δ ^ (u / (2 - u))) MeasureTheory.volume 0 1 :=
  roe_rpow_integrable δ hδ0

/-- `∫₀¹ δ^{u/(2-u)} du ≤ 2 / log (1/δ)` for `0 < δ < 1`. -/
theorem cro2_integral_rhs_le (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∫ u in (0 : ℝ)..1, δ ^ (u / (2 - u))) ≤ 2 / (-(Real.log δ)) :=
  roe_integral_rhs_le δ hδ0 hδ1

/-- The capped estimate in the variable `u = 1 - ρ²`: `∑_S 4 |S| (1-u)^{|S|-1} f̂(S)² ≤ δ^{u/(2-u)}
  ∑_S 4 |S| f̂(S)²`. -/
theorem cro2_master_sub {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (φ : ConfigSpace E → Bool)
    (Hcap : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
        (∑ S : Finset E, 4 * (S.card : ℝ) * (ρ ^ (S.card - 1)) ^ 2
            * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
          ≤ (maxInfl (OSSS.bernoulliWeight (1 / 2 : ℝ)) (fun ω => if φ ω then (1 : ℝ) else 0))
              ^ (2 / (1 + ρ ^ 2) - 1)
            * (∑ S : Finset E, 4 * (S.card : ℝ)
                * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2))
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∑ S : Finset E, 4 * (S.card : ℝ) * (1 - u) ^ (S.card - 1)
        * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
      ≤ (maxInfl (OSSS.bernoulliWeight (1 / 2 : ℝ)) (fun ω => if φ ω then (1 : ℝ) else 0))
          ^ (u / (2 - u))
        * (∑ S : Finset E, 4 * (S.card : ℝ)
            * (khc_fourierCoeff (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2) := by
  have hu1' : (0 : ℝ) ≤ 1 - u := by linarith
  set ρ := Real.sqrt (1 - u) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hρsq : ρ ^ 2 = 1 - u := Real.sq_sqrt hu1'
  have H := Hcap ρ hρ0 hρ1
  have hpow : ∀ S : Finset E, (ρ ^ (S.card - 1)) ^ 2 = (1 - u) ^ (S.card - 1) := by
    intro S; rw [← pow_mul, mul_comm, pow_mul, hρsq]
  have hexp : (2 : ℝ) / (1 + ρ ^ 2) - 1 = u / (2 - u) := by
    rw [hρsq]
    have h1 : (1 : ℝ) + (1 - u) = 2 - u := by ring
    rw [h1, div_sub_one (by linarith : (2 : ℝ) - u ≠ 0)]
    ring_nf
  rw [hexp] at H
  simp_rw [hpow] at H
  exact H

/-- **KKL inequality** for the uniform measure, Fourier form with constant `2` (after J. Kahn, G.
  Kalai, N. Linial, *The influence of variables on Boolean functions*, FOCS 1988; this proof
  follows D. Falik, A. Samorodnitsky, *Edge-isoperimetric inequalities and influences*, 2007): `2
  · ∑_{S ≠ ∅} f̂(S)² · log (1 / maxₑ Infₑ) ≤ ∑_S 4 |S| f̂(S)²` for every Boolean function. -/
theorem cro2_rhoOptimise : bph_RhoOptimise 2 := by
  intro E _ _ _ φ Hcap
  set f := fun ω => if φ ω then (1 : ℝ) else 0 with hf
  set cf := fun S : Finset E => (khc_fourierCoeff f S) ^ 2 with hcf
  set δ := maxInfl (OSSS.bernoulliWeight (1 / 2 : ℝ)) f with hδ
  have hcnn : ∀ S, 0 ≤ cf S := fun S => by positivity
  have hδnn : 0 ≤ δ := by
    rw [hδ]
    exact kkl_maxInfl_nonneg
      (OSSS.bernoulliWeight_isProbWeight (E := E) (by norm_num) (by norm_num)) f
  have hgain := roe_logGain_four (d := fun S : Finset E => S.card) hcnn hδnn
    (fun u hu0 hu1 => cro2_master_sub φ Hcap u hu0 hu1)
  simp only [ne_eq, Finset.card_eq_zero, Finset.filter_ne'] at hgain
  exact hgain

end StatMech.Probability
