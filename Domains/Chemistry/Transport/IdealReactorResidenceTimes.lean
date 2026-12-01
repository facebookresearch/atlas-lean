/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.Transport.StirredTankStepResponse
public import Mathlib.Probability.HasLaw

import MathlibExt.Probability.Distributions.ExponentialMoments
import PhyslibExt.Chemistry.PlugFlow

/-!
# Residence-time laws of ideal reactors

Let `V > 0` be the fixed volume swept by a constant volumetric flow `Q > 0`, and let
`τ = V / Q`. Disconnected volume does not participate in the flow and is not part of `V`.
In the perfectly mixed, constant-density model, the effluent concentration equals the tank
concentration. Starting with no tracer and stepping the inlet to `cin > 0` at time zero,
with no tracer reaction or loss and no change to the flow, the normalized response is the CDF
of the exponential law of rate `1 / τ`. Its density is `τ⁻¹ * exp (-θ / τ)` for `θ ≥ 0`
and zero otherwise. In ideal plug flow with no dispersion or bypass, each element traverses
the full swept volume on the clock `v = Q * t`. Its time is then exactly `τ`, so under any
probability measure on the feed elements its law is the unit point mass at `τ`. The CDF takes
value one at the atom; there is no Lebesgue density. Both means are `τ`.

## References

- James B. Rawlings and John G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
  2nd ed., paperback, 7th printing, Nob Hill Publishing (November 2026), §8.2.3
  (Eq. 8.8 and the normalized step response, p. 435; Eq. 8.10 and its mean, pp. 437–438)
  and §8.2.4 (the moving front, point mass and Eq. 8.15, pp. 438–440).
  The source's Heaviside formula is specified away from the jump; the CDF here is right-continuous.
-/

public section

open Engineering.Process.CSTR MeasureTheory ProbabilityTheory Set

namespace Chemistry.Transport

/-- **Residence-time distributions of the ideal stirred tank and plug-flow reactor.** For fixed
swept volume `V > 0` and constant volumetric flow `Q > 0`, let `τ = V / Q`.
In the perfectly mixed, constant-density tank, use the conservative CSTR solution with initial
tracer concentration zero, zero loss rate and constant step inlet concentration `cin > 0`.
The effluent concentration is the tank concentration. Extended by zero before time zero, its
ratio to `cin` is the CDF of the probability law `expMeasure τ⁻¹`, whose Lebesgue density is
`exponentialPDFReal τ⁻¹`: `τ⁻¹ * exp (-θ / τ)` at `θ ≥ 0` (including zero) and zero otherwise.
In plug flow, with no dispersion or bypass, assume each feed element traverses the entire swept
volume, `Q * T ω = V`. For any probability measure `P` on the feed elements, every `T ω` equals
`τ` and `T` has law `Measure.dirac τ` under `P`. This law has CDF zero below `τ` and one at and
above `τ`, and is not absolutely continuous with respect to Lebesgue measure. Both means are `τ`.
Only swept volume enters: changing a disconnected volume while leaving `V` and `Q` fixed does
not affect either law.

James B. Rawlings and John G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*, 2nd ed.,
7th printing, §8.2.3, Eqs. 8.8 and 8.10 (pp. 435, 437–438), and §8.2.4, Eq. 8.15 (pp. 438–440).
The value at the plug-flow atom uses the right-continuous CDF convention. -/
theorem ideal_reactor_residence_time_laws {V Q : ℝ} (hV : 0 < V) (hQ : 0 < Q) :
    let τ := V / Q
    let μ := expMeasure τ⁻¹
    let ν := Measure.dirac τ
    IsProbabilityMeasure μ ∧
      (∀ cin : ℝ, 0 < cin →
        (fun t ↦ if 0 ≤ t then solution V Q 0 cin 0 t / cin else 0) = (cdf μ : ℝ → ℝ)) ∧
      μ = volume.withDensity (fun t ↦ ENNReal.ofReal (exponentialPDFReal τ⁻¹ t)) ∧
      (∀ θ, exponentialPDFReal τ⁻¹ θ = if 0 ≤ θ then τ⁻¹ * Real.exp (-θ / τ) else 0) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → ℝ),
        (∀ ω, Q * T ω = V) → (∀ ω, T ω = τ) ∧ HasLaw T ν P) ∧
      (∀ θ, cdf ν θ = if θ < τ then 0 else 1) ∧
      ¬ ν ≪ volume ∧ (∫ θ, θ ∂μ) = τ ∧ (∫ θ, θ ∂ν) = τ := by
  intro τ μ ν
  have hr : 0 < τ⁻¹ := inv_pos.mpr (div_pos hV hQ)
  have hrate : τ⁻¹ = Q / V := inv_div _ _
  refine ⟨isProbabilityMeasure_expMeasure hr, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cin hcin
    rw [show μ = expMeasure (Q / V) from congrArg expMeasure hrate]
    exact (stirredTankStepResponse hV hQ hcin).2.1
  · intro θ
    have hexp : -(τ⁻¹ * θ) = -θ / τ := by rw [div_eq_mul_inv, neg_mul, mul_comm τ⁻¹ θ]
    simp only [exponentialPDFReal, gammaPDFReal, Real.rpow_one, Real.Gamma_one, div_one, sub_self,
      Real.rpow_zero, mul_one, hexp]
  · intro Ω _ P _ T htravel
    have hend : Q * τ = V :=
      (Chemistry.PlugFlow.batch_in_residence_time hQ hV.le (fun _ : ℝ ↦ 0) 0).2.1.2 id
    have hT (ω : Ω) : T ω = τ := mul_left_cancel₀ hQ.ne' ((htravel ω).trans hend.symm)
    exact ⟨hT, hasLaw_dirac_of_ae_eq (ae_of_all P hT)⟩
  · intro θ
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases hθ : θ < τ
    · simp [hθ, hθ.not_ge]
    · simp [hθ, le_of_not_gt hθ]
  · intro h
    have hnull := h (s := ({τ} : Set ℝ)) (by simp)
    simp [ν] at hnull
  · rw [integral_id_expMeasure hr, inv_inv]
  · exact integral_dirac id τ

end Chemistry.Transport
