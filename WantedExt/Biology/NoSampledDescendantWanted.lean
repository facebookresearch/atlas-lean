/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # No sampled descendants in the sampled-ancestor birth–death process -/

@[expose] public section

namespace WantedExt.Biology.NoSampledDescendantWanted

open MeasureTheory Filter Topology Set
open scoped unitInterval

/-- **Sampling noise.** Functions from `ℕ × Fin 3` to `[0,1]` (`unitInterval`),
one triple of coordinates per binary-tree vertex rooted at `0`. Coordinate `(a, 0)`
is the event clock of vertex `a`, `(a, 1)` is the event type, and `(a, 2)` is the
present-day or removal mark. The children of vertex `a` are `2 * a + 1` and
`2 * a + 2`. Independence and uniformity of the coordinates are given by
`samplingNoiseLaw`, not by this type. -/
abbrev SamplingNoise := (ℕ × Fin 3) → unitInterval

/-- **Sampling noise law.** `Measure.infinitePi` over `ℕ × Fin 3` of the uniform
(Lebesgue `volume`) measure on `[0,1]` (`unitInterval`): each coordinate has the
Lebesgue (uniform) measure on `[0,1]`. Under this measure all coordinates `u (a, i)`
are independent and uniform on `[0,1]`. -/
noncomputable def samplingNoiseLaw : Measure SamplingNoise :=
  Measure.infinitePi (fun _ : ℕ × Fin 3 => (volume : Measure unitInterval))

/-- **Has sample at depth.** Detect a sample within a generation cutoff, starting with
vertex `a` at time `t` before the present. Depth `0` is `false`. At depth `d + 1`,
with `rate = birthRate + μ + ψ`, the lifetime is `-Real.log u (a, 0) / rate`, that is
`−log u(a,0)/(birthRate+μ+ψ)`. If `t < lifetime`, the present-sampling test
`u (a, 2) < ρ` decides (`true` iff the inequality holds). Otherwise the event type is
read from `u (a, 1)`: birth if `u (a, 1) < birthRate / rate`, death if
`u (a, 1) < (birthRate + μ) / rate`, else a sampling event. Birth returns the
disjunction (`||`) of the daughters `2 * a + 1` and `2 * a + 2` at depth `d` and time
`t - lifetime`; death returns `false`; a sampling event returns `true`, whatever the
removal outcome. Logarithms and division are totalized on null endpoint noise and
outside admissible parameters. -/
noncomputable def hasSampleAtDepth (u : SamplingNoise) (birthRate μ ψ ρ : ℝ) :
    ℕ → ℕ → ℝ → Bool
  | 0, _, _ => false
  | d + 1, a, t =>
      let rate := birthRate + μ + ψ
      let lifetime := -Real.log (u (a, 0) : ℝ) / rate
      if t < lifetime then
        if (u (a, 2) : ℝ) < ρ then true else false
      else if (u (a, 1) : ℝ) < birthRate / rate then
        hasSampleAtDepth u birthRate μ ψ ρ d (2 * a + 1) (t - lifetime) ||
          hasSampleAtDepth u birthRate μ ψ ρ d (2 * a + 2) (t - lifetime)
      else if (u (a, 1) : ℝ) < (birthRate + μ) / rate then false
      else true

/-- **No sampled descendant probability.** Probability that one lineage alive `t` units
before the present has no sampled descendants: no finite generation cutoff detects
a through-time or present-day sample. -/
noncomputable def noSampledDescendantProb (birthRate μ ψ ρ t : ℝ) : ℝ :=
  (samplingNoiseLaw {u | ∀ d : ℕ, hasSampleAtDepth u birthRate μ ψ ρ d 0 t = false}).toReal

/-- **Sampled ancestor probability.** Probability that a through-time sampled individual
at time `t` is a sampled ancestor. The independent root mark decides removal with
probability `r`; the subtree rooted at `1` is its fresh continuation after sampling and
must contain a further sample. The focal sample itself is excluded from this subtree. -/
noncomputable def sampledAncestorProb (birthRate μ ψ r ρ t : ℝ) : ℝ :=
  (samplingNoiseLaw {u | r ≤ (u (0, 2) : ℝ) ∧
    ∃ d : ℕ, hasSampleAtDepth u birthRate μ ψ ρ d 1 t = true}).toReal

/-- **Probability that a lineage has no sampled descendants.** For the sampled-ancestor
birth–death process with time running backwards from the present, one lineage at time `t`,
birth rate `birthRate > 0`, death rate `μ ≥ 0`, through-time sampling rate `ψ ≥ 0`,
removal probability `r ∈ [0,1]` and present-day sampling probability `ρ ∈ [0,1]`, the
no-sampled-descendant probability `p₀` takes values in `[0,1]` and satisfies `p₀ 0 = 1 - ρ`
and the backward Riccati equation `p₀'(t) = μ - (birthRate + μ + ψ) p₀(t) + birthRate p₀(t)^2`
(derivative within `[0,∞)`). With `c₁ = √((birthRate - μ - ψ)^2 + 4 birthRate ψ)` and
`c₂ = -(birthRate - μ - 2 birthRate ρ - ψ)/c₁`, `0 < c₁ ↔ 0 < ψ ∨ birthRate ≠ μ`; if `0 < c₁`
then `p₀ t = (1/(2 birthRate))(birthRate + μ + ψ + c₁ (e^{-c₁ t}(1 - c₂) - (1 + c₂))/(e^{-c₁ t}(1 -
c₂) + (1 + c₂)))`.
If moreover `0 < ψ + ρ` then `p₀` tends to `q = (birthRate + μ + ψ - c₁)/(2 birthRate)`, the least
root of `birthRate x^2 - (birthRate + μ + ψ) x + μ = 0`. If `ψ = ρ = 0` then `p₀ ≡ 1`; if `ψ = 0`
and `birthRate = μ` then `p₀ t = 1 - ρ/(1 + birthRate ρ t)`. A through-time sampled individual at
time `t` is a sampled ancestor with probability `(1 - r)(1 - p₀ t)`, with an independent
non-removal mark and continuation.

Sources: A. Gavryushkina, D. Welch, T. Stadler and A. J. Drummond,
"Bayesian inference of sampled ancestor trees for epidemiology and fossil calibration" (2014),
Methods, "The sampled ancestor birth-death model", https://doi.org/10.1371/journal.pcbi.1003919;
T. Stadler, "Sampling-through-time in birth-death trees", Journal of Theoretical Biology 267
(2010), 396–404, https://doi.org/10.1016/j.jtbi.2010.09.010. -/
public theorem_wanted noSampledDescendant_probability (birthRate μ ψ r ρ : ℝ)
    (hbirthRate : 0 < birthRate) (hμ : 0 ≤ μ) (hψ : 0 ≤ ψ) (hr : r ∈ Icc 0 1) (hρ : ρ ∈ Icc 0 1) :
    let p₀ := noSampledDescendantProb birthRate μ ψ ρ
    let c₁ := Real.sqrt ((birthRate - μ - ψ) ^ 2 + 4 * birthRate * ψ)
    let c₂ := -(birthRate - μ - 2 * birthRate * ρ - ψ) / c₁
    let q := (birthRate + μ + ψ - c₁) / (2 * birthRate)
    (∀ t : ℝ, 0 ≤ t → p₀ t ∈ Icc 0 1) ∧
      p₀ 0 = 1 - ρ ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt p₀
        (μ - (birthRate + μ + ψ) * p₀ t + birthRate * (p₀ t) ^ 2) (Ici 0) t) ∧
      (0 < c₁ ↔ 0 < ψ ∨ birthRate ≠ μ) ∧
      (0 < c₁ → ∀ t : ℝ, 0 ≤ t →
        0 < Real.exp (-c₁ * t) * (1 - c₂) + (1 + c₂) ∧
        p₀ t = 1 / (2 * birthRate) * (birthRate + μ + ψ + c₁ *
          ((Real.exp (-c₁ * t) * (1 - c₂) - (1 + c₂)) /
            (Real.exp (-c₁ * t) * (1 - c₂) + (1 + c₂))))) ∧
      (0 < c₁ → 0 < ψ + ρ →
        Tendsto p₀ atTop (𝓝 q) ∧
        birthRate * q ^ 2 - (birthRate + μ + ψ) * q + μ = 0 ∧
        ∀ z : ℝ, birthRate * z ^ 2 - (birthRate + μ + ψ) * z + μ = 0 → q ≤ z) ∧
      (ψ = 0 → ρ = 0 → ∀ t : ℝ, 0 ≤ t → p₀ t = 1) ∧
      (ψ = 0 → birthRate = μ → ∀ t : ℝ, 0 ≤ t →
        p₀ t = 1 - ρ / (1 + birthRate * ρ * t)) ∧
      (∀ t : ℝ, 0 ≤ t → sampledAncestorProb birthRate μ ψ r ρ t = (1 - r) * (1 - p₀ t))

end WantedExt.Biology.NoSampledDescendantWanted
