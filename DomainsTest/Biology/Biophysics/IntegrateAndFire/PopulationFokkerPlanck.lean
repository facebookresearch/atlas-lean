/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.IntegrateAndFire.PopulationFokkerPlanck

/-! Tests: the extension past the threshold, the drift, the stationary profile at the threshold,
and the threshold and conservation conclusions of the population Fokker–Planck theorems. -/

namespace DomainsTest.Biology.Biophysics.IntegrateAndFire.PopulationFokkerPlanck

open MeasureTheory Set Filter Topology
open WantedExt.Biology.PopulationFokkerPlanckWanted
open scoped ContDiff

/-- Up to the threshold the extended density is the density. -/
example (θ v : ℝ) (p : ℝ → ℝ) (hv : v ≤ θ) : extendDensity θ p v = p v := by
  simp [extendDensity, hv]

/-- Past the threshold `θ = 0` the extension is linear with the left derivative as slope. -/
example (p : ℝ → ℝ) : extendDensity 0 p 2 = p 0 + 2 * derivWithin p (Iic 0) 0 := by
  norm_num [extendDensity]

/-- The drift is `(V_L + μ - x) / τ`. -/
example (τ VL μ : ℝ) (x : Fin 1 → ℝ) : ouDrift τ VL μ x 0 = (VL + μ - x 0) / τ := rfl

/-- The stationary profile vanishes at the threshold. -/
example (τ VL θ Vr μ σ q : ℝ) : stationaryProfile τ VL θ Vr μ σ q θ = 0 := by
  simp [stationaryProfile]

/-- Under the hypotheses of `lif_fokkerPlanck` the density vanishes at the threshold and the
firing rate is the flux through it. -/
example
    (N : ℕ) (hN : 0 < N) (τ VL θ Vr tref : ℝ)
    (hτ : 0 < τ) (hreset : Vr < θ) (href : 0 ≤ tref)
    (meanKick meanSqKick driftScale noiseScale : ℝ)
    (hmoment : 0 ≤ meanSqKick) (hscale : 0 < driftScale ∧ 0 < noiseScale)
    (μ σ Q : ℝ → ℝ) (p pt : ℝ → ℝ → ℝ)
    (hstats : ∀ t : ℝ, 0 ≤ t →
      μ t = driftScale * meanKick * (N : ℝ) * Q t ∧
      σ t ^ 2 = noiseScale * meanSqKick * (N : ℝ) * Q t)
    (hσ : ∀ t : ℝ, 0 ≤ t → 0 < σ t)
    (hQ : ContinuousOn Q (Ici (-tref)) ∧ ∀ t ∈ Ici (-tref), 0 ≤ Q t)
    (hp : ∀ t : ℝ, 0 ≤ t →
      ContinuousOn (fun v => p v t) (Iic θ) ∧
      ContDiffOn ℝ 2 (fun v => p v t) (Iio θ \ {Vr}) ∧
      DifferentiableWithinAt ℝ (fun v => p v t) (Iic θ) θ ∧
      ContinuousOn (fun v => pt v t) (Iio θ) ∧
      ∀ v ∈ Iio θ, 0 ≤ p v t)
    (htime : ∀ (v t : ℝ), v < θ → 0 ≤ t →
      HasDerivWithinAt (fun s => p v s) (pt v t) (Ici 0) t)
    (hint : ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun v => p v t) (Iio θ) ∧
      IntegrableOn (fun v => v * p v t) (Iio θ) ∧
      IntegrableOn (fun v => pt v t) (Iio θ))
    (htail : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun v => p v t) atBot (𝓝 0) ∧
      Tendsto (fun v => v * p v t) atBot (𝓝 0))
    (hmassDiff : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s => ∫ v in Iio θ, p v s)
        (∫ v in Iio θ, pt v t) (Ici 0) t)
    (htestDiff : ∀ (t : ℝ), 0 ≤ t → ∀ (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      HasDerivWithinAt (fun s => ∫ v in Iio θ, p v s * φ v)
        (∫ v in Iio θ, pt v t * φ v) (Ici 0) t)
    (hbalance : ∀ (t : ℝ), 0 ≤ t → ∀ (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ v in Iio θ, pt v t * φ v) =
        (∫ v in Iio θ, p v t *
          ((VL + μ t - v) / τ * deriv φ v +
            (σ t ^ 2 / (2 * τ)) * deriv (deriv φ) v)) +
          Q (t - tref) * φ Vr - Q t * φ θ)
    (hnorm : (∫ v in Iio θ, p v 0) + (∫ u in (-tref)..0, Q u) = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    p θ t = 0 ∧ Q t = populationFlux τ VL θ (μ t) (σ t) (fun w => p w t) θ :=
  let h := (lif_fokkerPlanck N hN τ VL θ Vr tref hτ hreset href meanKick meanSqKick driftScale
    noiseScale hmoment hscale μ σ Q p pt hstats hσ hQ hp htime hint htail hmassDiff htestDiff
    hbalance hnorm).2.2.2.1 t ht
  ⟨h.1, h.2.1⟩

/-- Under the hypotheses of `lif_fokkerPlanck`, active and refractory neurons have total mass one
at every time. -/
example
    (N : ℕ) (hN : 0 < N) (τ VL θ Vr tref : ℝ)
    (hτ : 0 < τ) (hreset : Vr < θ) (href : 0 ≤ tref)
    (meanKick meanSqKick driftScale noiseScale : ℝ)
    (hmoment : 0 ≤ meanSqKick) (hscale : 0 < driftScale ∧ 0 < noiseScale)
    (μ σ Q : ℝ → ℝ) (p pt : ℝ → ℝ → ℝ)
    (hstats : ∀ t : ℝ, 0 ≤ t →
      μ t = driftScale * meanKick * (N : ℝ) * Q t ∧
      σ t ^ 2 = noiseScale * meanSqKick * (N : ℝ) * Q t)
    (hσ : ∀ t : ℝ, 0 ≤ t → 0 < σ t)
    (hQ : ContinuousOn Q (Ici (-tref)) ∧ ∀ t ∈ Ici (-tref), 0 ≤ Q t)
    (hp : ∀ t : ℝ, 0 ≤ t →
      ContinuousOn (fun v => p v t) (Iic θ) ∧
      ContDiffOn ℝ 2 (fun v => p v t) (Iio θ \ {Vr}) ∧
      DifferentiableWithinAt ℝ (fun v => p v t) (Iic θ) θ ∧
      ContinuousOn (fun v => pt v t) (Iio θ) ∧
      ∀ v ∈ Iio θ, 0 ≤ p v t)
    (htime : ∀ (v t : ℝ), v < θ → 0 ≤ t →
      HasDerivWithinAt (fun s => p v s) (pt v t) (Ici 0) t)
    (hint : ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun v => p v t) (Iio θ) ∧
      IntegrableOn (fun v => v * p v t) (Iio θ) ∧
      IntegrableOn (fun v => pt v t) (Iio θ))
    (htail : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun v => p v t) atBot (𝓝 0) ∧
      Tendsto (fun v => v * p v t) atBot (𝓝 0))
    (hmassDiff : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s => ∫ v in Iio θ, p v s)
        (∫ v in Iio θ, pt v t) (Ici 0) t)
    (htestDiff : ∀ (t : ℝ), 0 ≤ t → ∀ (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      HasDerivWithinAt (fun s => ∫ v in Iio θ, p v s * φ v)
        (∫ v in Iio θ, pt v t * φ v) (Ici 0) t)
    (hbalance : ∀ (t : ℝ), 0 ≤ t → ∀ (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ v in Iio θ, pt v t * φ v) =
        (∫ v in Iio θ, p v t *
          ((VL + μ t - v) / τ * deriv φ v +
            (σ t ^ 2 / (2 * τ)) * deriv (deriv φ) v)) +
          Q (t - tref) * φ Vr - Q t * φ θ)
    (hnorm : (∫ v in Iio θ, p v 0) + (∫ u in (-tref)..0, Q u) = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ v in Iio θ, p v t) + (∫ u in (t - tref)..t, Q u) = 1 :=
  (lif_fokkerPlanck N hN τ VL θ Vr tref hτ hreset href meanKick meanSqKick driftScale
    noiseScale hmoment hscale μ σ Q p pt hstats hσ hQ hp htime hint htail hmassDiff htestDiff
    hbalance hnorm).2.2.2.2.1 t ht

/-- From the weak balance alone, the firing rate is `-σ²/(2τ)` times the left derivative of the
density at the threshold. -/
example
    (τ VL θ Vr tref : ℝ)
    (hτ : 0 < τ) (hreset : Vr < θ) (href : 0 ≤ tref)
    (μ σ Q : ℝ → ℝ) (p pt : ℝ → ℝ → ℝ)
    (hσ : ∀ t : ℝ, 0 ≤ t → 0 < σ t)
    (hQ : ContinuousOn Q (Ici (-tref)) ∧ ∀ t ∈ Ici (-tref), 0 ≤ Q t)
    (hp : ∀ t : ℝ, 0 ≤ t →
      ContinuousOn (fun v => p v t) (Iic θ) ∧
      ContDiffOn ℝ 2 (fun v => p v t) (Iio θ \ {Vr}) ∧
      DifferentiableWithinAt ℝ (fun v => p v t) (Iic θ) θ ∧
      ContinuousOn (fun v => pt v t) (Iio θ) ∧
      ∀ v ∈ Iio θ, 0 ≤ p v t)
    (htime : ∀ (v t : ℝ), v < θ → 0 ≤ t →
      HasDerivWithinAt (fun s => p v s) (pt v t) (Ici 0) t)
    (hint : ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun v => p v t) (Iio θ) ∧
      IntegrableOn (fun v => v * p v t) (Iio θ) ∧
      IntegrableOn (fun v => pt v t) (Iio θ))
    (hmassDiff : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s => ∫ v in Iio θ, p v s)
        (∫ v in Iio θ, pt v t) (Ici 0) t)
    (hbalance : ∀ (t : ℝ), 0 ≤ t → ∀ (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ v in Iio θ, pt v t * φ v) =
        (∫ v in Iio θ, p v t *
          ((VL + μ t - v) / τ * deriv φ v +
            (σ t ^ 2 / (2 * τ)) * deriv (deriv φ) v)) +
          Q (t - tref) * φ Vr - Q t * φ θ)
    (hnorm : (∫ v in Iio θ, p v 0) + (∫ u in (-tref)..0, Q u) = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    Q t = -(σ t ^ 2 / (2 * τ)) * derivWithin (fun v => p v t) (Iic θ) θ :=
  ((lif_fokkerPlanck_of_balance τ VL θ Vr tref hτ hreset href μ σ Q p pt hσ hQ hp htime hint
    hmassDiff hbalance hnorm).2.2.2.1 t ht).2.2

end DomainsTest.Biology.Biophysics.IntegrateAndFire.PopulationFokkerPlanck
