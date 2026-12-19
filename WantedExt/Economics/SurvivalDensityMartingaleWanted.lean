/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Stopping

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace WantedExt.Economics.SurvivalDensityMartingaleWanted

noncomputable def cumIntensity {Ω : Type*} (lam : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..(u : ℝ), lam s.toNNReal ω ∂volume

noncomputable def growth {Ω : Type*} (lam : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (cumIntensity lam u ω)

noncomputable def compDefault {Ω : Type*} (lam : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Set.indicator {a | τ a ≤ (↑t : WithTop ℝ≥0)} 1 ω
    - ∫ s in (0 : ℝ)..((t ⊓ WithTop.untopD t (τ ω) : ℝ≥0) : ℝ),
      lam s.toNNReal ω ∂volume

noncomputable def survivalDensity {Ω : Type*} (lam : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Set.indicator {a | (↑(t ⊓ T) : WithTop ℝ≥0) < τ a} 1 ω * growth lam (t ⊓ T) ω

/-- **Survival density is a uniformly integrable martingale.** On a probability space with a
filtration indexed by nonnegative reals satisfying the usual conditions (right-continuous and
complete), let `τ` be a stopping time valued in `(0, ∞]`, and let `lam` be a strictly positive
adapted intensity whose paths are almost surely time-integrable on every horizon `u ≤ ϑ` for
the `ϑ` below, such that the compensated default indicator
`M t = 1_{τ ≤ t} - ∫₀^{t ⊓ τ} lam` is a martingale. Assume `exp (q ∫₀^ϑ lam)` is integrable
for some non-random `ϑ > 0` and `q ≥ 1`. Then for every non-random maturity `T ≤ ϑ`, with
`Λ u = exp(∫₀^u lam)`, the non-negative survival density `Z t = 1_{τ > t ⊓ T} Λ (t ⊓ T)` is a
uniformly integrable martingale, almost surely strictly positive on `{t < τ}`.

The path integrability on horizons `u ≤ ϑ` expresses the finiteness implicit in the source's
exponential-moment condition for the strictly positive intensity.

Source: P. Collin-Dufresne, R. Goldstein and J. Hugonnier, “A general formula for valuing
defaultable securities”, Econometrica 72(5) (2004), 1377–1407,
https://doi.org/10.1111/j.1468-0262.2004.00538.x (see also
https://www.epfl.ch/labs/sfi-jh/wp-content/uploads/2019/07/formula.pdf), Appendix A,
Lemma A.2. -/
theorem_wanted survival_density_martingale {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (hComplete : F.IsComplete P)
    (hRightCont : F.IsRightContinuous)
    (τ : Ω → WithTop ℝ≥0)
    (hτ : IsStoppingTime F τ)
    (hτpos : ∀ ω, 0 < τ ω)
    (lam : ℝ≥0 → Ω → ℝ)
    (hlam_pos : ∀ t ω, 0 < lam t ω)
    (hlam_adapt : Adapted F lam)
    (ϑ : ℝ≥0) (hϑ : 0 < ϑ)
    (hlam_time_int : ∀ u : ℝ≥0, u ≤ ϑ → ∀ᵐ ω ∂P,
      IntervalIntegrable (fun s : ℝ => lam s.toNNReal ω) volume 0 (u : ℝ))
    (hM : Martingale (compDefault lam τ) F P)
    (q : ℝ) (hq : 1 ≤ q)
    (hExpInt : Integrable (fun ω => Real.exp (q * cumIntensity lam ϑ ω)) P)
    (T : ℝ≥0) (hT : T ≤ ϑ) :
    Martingale (survivalDensity lam τ T) F P
      ∧ UniformIntegrable (survivalDensity lam τ T) 1 P
      ∧ (∀ t ω, 0 ≤ survivalDensity lam τ T t ω)
      ∧ ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (↑t : WithTop ℝ≥0) < τ ω → 0 < survivalDensity lam τ T t ω

end WantedExt.Economics.SurvivalDensityMartingaleWanted
