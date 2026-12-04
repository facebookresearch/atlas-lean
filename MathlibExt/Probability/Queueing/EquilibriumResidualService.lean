/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Queueing.EquilibriumResidualMeasure
import Mathlib.MeasureTheory.Integral.Layercake
import MathlibExt.Probability.Distributions.ExponentialMemoryless

/-!
# Equilibrium residual service time

For a probability law supported on the nonnegative reals with positive finite mean, the
normalized strict survival function is a probability density on the nonnegative half-line.
Its nonnegative integer moments are given by the next service moment, divided by the mean
and the new moment order, even when the numerator is infinite. A positive-rate exponential
law is fixed by this construction. No renewal-process interpretation is asserted.

## References

- Ivo Adan and Jacques Resing, *Queueing Systems*, lecture notes, Eindhoven University of
  Technology, 26 March 2015, §7.7, p. 71, the displays for $f_R(t)$ and $E(R^n)$;
  §2.4.3, p. 13, for the exponential distribution.
  https://www.win.tue.nl/~iadan/queueing.pdf
-/

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-- **Equilibrium residual service time.** For a probability law `μ` on the reals, let `m`
be the nonnegative integral of $x \mapsto \max(x,0)$ against `μ`, and let `ρ` be the law
candidate with density $\mu((t,\infty))/m$ on $[0,\infty)$ and zero elsewhere, with division
in the extended nonnegative reals. The strict tail is $1-F_\mu(t)$, even at atoms.

If `μ` gives no mass to negative values and $0<m<\infty$, the unnormalized tail integrates
on $[0,\infty)$ to `m`, `ρ` is a probability measure, and its $n$-th moment for every natural
$n$ is $\int x^{n+1}\,d\mu(x)/((n+1)m)$. Moments are nonnegative integrals, including the
value $\infty$. If `μ` is exponential of positive rate, `ρ = μ`.

Source: Ivo Adan and Jacques Resing, *Queueing Systems*, §7.7, p. 71 (density and moments)
and §2.4.3 (exponential law). The measure formulation does not require a service density. -/
public theorem equilibrium_residual_service (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    let m := ∫⁻ x, ENNReal.ofReal x ∂μ
    let ρ := (volume.restrict (Ici 0)).withDensity (fun t ↦ μ (Ioi t) / m)
    (∀ t : ℝ, ENNReal.ofReal (1 - cdf μ t) = μ (Ioi t)) ∧
      (μ (Iio 0) = 0 → 0 < m → m < ∞ →
        (∫⁻ t in Ici 0, μ (Ioi t)) = m ∧ IsProbabilityMeasure ρ ∧
        ∀ n : ℕ, (∫⁻ t, ENNReal.ofReal (t ^ n) ∂ρ) =
          (∫⁻ x, ENNReal.ofReal (x ^ (n + 1)) ∂μ) / ((↑(n + 1) : ℝ≥0∞) * m)) ∧
      (∀ r > 0, μ = expMeasure r → ρ = μ) := by
  dsimp only
  rw [← equilibriumResidualMeasure_eq_withDensity]
  refine ⟨?_, ?_, ?_⟩
  · intro t
    rw [← survival_eq_one_sub_cdf, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  · intro hμ hm₀ hm₁
    have hae : ∀ᵐ x ∂μ, 0 ≤ x := by
      rwa [ae_iff, show {x : ℝ | ¬ 0 ≤ x} = Iio 0 by ext; simp]
    have hmean : (∫⁻ t in Ici 0, μ (Ioi t)) = ∫⁻ x, ENNReal.ofReal x ∂μ := by
      rw [← restrict_Ioi_eq_restrict_Ici]
      exact (lintegral_eq_lintegral_meas_lt μ hae measurable_id.aemeasurable).symm
    exact ⟨hmean, ⟨equilibriumResidualMeasure_univ hμ hm₀ hm₁⟩,
      lintegral_pow_equilibriumResidualMeasure hμ hm₀ hm₁⟩
  · rintro r hr rfl
    exact equilibriumResidualMeasure_expMeasure hr

end ProbabilityTheory
