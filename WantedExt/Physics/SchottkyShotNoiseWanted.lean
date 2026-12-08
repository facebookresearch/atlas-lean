/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonPointProcess
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance

/-! # Schottky shot-noise formula -/

open MeasureTheory ProbabilityTheory Set

namespace WantedExt.Physics

/-- Independent carriers of charge `q ≠ 0` arrive at rate `r > 0` as a Poisson point process
on `[t - T, t]`, where `T > 0`. A measurable nonnegative impulse response `g`, supported on
`[0, T]`, has positive finite DC integral `G` and finite squared integral `G₂`. The filtered
output `X η = q * ∫ s, g (t - s) ∂η` is integrable and square-integrable, with mean `q * r * G`
and variance `q ^ 2 * r * G₂`. For unit DC gain, its mean is `Ibar = q * r` and its variance is
`2 * q * Ibar * B`, where `B = G₂ / (2 * G ^ 2)` is the equivalent noise bandwidth.

Integrability and square-integrability of the output are included explicitly to ensure that
the real-valued expectation and variance represent finite moments.

Sources: G. Last and M. Penrose, *Lectures on the Poisson Process* (21 August 2017),
Proposition 2.7, Theorem 4.1 and Eq. (4.26); MIT Department of Physics, *Johnson Noise and
Shot Noise* (Junior Lab guide, 2016–2017), Eq. (16); W. Schottky, *Über spontane
Stromschwankungen in verschiedenen Elektrizitätsleitern*, Annalen der Physik 362(23),
541–567 (1918), doi:10.1002/andp.19183622304. -/
public theorem_wanted schottky_shotNoise {q r t T : ℝ} (hq : q ≠ 0) (hr : 0 < r)
    (hT : 0 < T) (g : ℝ → ℝ) (hg : Measurable g) (hg_nonneg : ∀ u, 0 ≤ g u)
    (hg_support : ∀ u, u ∉ Icc 0 T → g u = 0)
    (hg_integrable : IntegrableOn g (Icc 0 T))
    (hg_sq_integrable : IntegrableOn (fun u => g u ^ 2) (Icc 0 T))
    (hg_pos : 0 < ∫ u in Icc 0 T, g u) :
    let μ : Measure ℝ := r.toNNReal • (volume : Measure ℝ).restrict (Icc (t - T) t)
    let P := MathlibExt.Probability.PoissonPointProcess.poissonPointProcess μ
    let X : Measure ℝ → ℝ := fun η => q * ∫ s, g (t - s) ∂η
    let G : ℝ := ∫ u in Icc 0 T, g u
    let G₂ : ℝ := ∫ u in Icc 0 T, g u ^ 2
    let Ibar : ℝ := q * r
    let B : ℝ := G₂ / (2 * G ^ 2)
    Integrable X P ∧ MemLp X 2 P ∧
    (∫ η, X η ∂P) = q * r * G ∧
    variance X P = q ^ 2 * r * G₂ ∧
    (G = 1 → (∫ η, X η ∂P) = Ibar ∧ variance X P = 2 * q * Ibar * B)

end WantedExt.Physics
