/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Kinetics.ButlerVolmer

/-! # Tafel asymptotes of the Butler–Volmer current -/

namespace WantedExt.Chemistry

open Filter Topology
open Domains.Chemistry.Kinetics.ButlerVolmer

/-- With `0 < j₀`, independently positive transfer coefficients `0 < αₐ`, `0 < α_c`,
electron count `n ≥ 1` and temperature factor `0 < f`, the oxidation-positive Butler–Volmer net
current approaches the anodic and cathodic Tafel lines as the overpotential tends to positive
and negative infinity, respectively. The sign conditions `0 < j η ↔ 0 < η` and
`j η < 0 ↔ η < 0` make `Real.log (j η / j₀)` meaningful on the positive branch and
`Real.log (-j η / j₀)` meaningful on the negative branch. For `L = log (|j| / j₀)`, their
slopes in the `(L, η)` plane are `1 / (αₐ * n * f)` and `-1 / (α_c * n * f)`. Both extrapolated
lines pass through the origin, corresponding to current magnitude `j₀`, whereas the actual
equilibrium net current is zero.

The electron count `n ≥ 1` is a natural number coerced to the real argument of
`netCurrentDensity`. Positive absolute temperature is represented by `hf : 0 < f`, where
physically `f = F / (R * T)` with positive Faraday constant `F`, gas constant `R`, and temperature
`T`. The transfer coefficients are independently positive; their sum need not equal one.
For positive overpotential the absolute anodic deviation has the stated logarithmic correction.
Its ratio to `exp (-((αₐ + α_c) * n * f * η))` tends to `1 / (αₐ * n * f)`, specifying its
exponential decay.

Sources: M. Z. Bazant, *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare, Spring 2014,
Lecture 13, §3B (Tafel response, slope and intercept, Fig. 1: asymptotic straight lines and
exchange-current intercept); E. R. Cohen et al., *Quantities, Units and Symbols in Physical
Chemistry* (IUPAC Green Book), 3rd ed. (2007), §2.13, p. 72 (experimental Tafel slope at fixed
concentrations, temperature and pressure; note 25 uses complementary transfer coefficients),
[doi:10.1039/9781847557889](https://doi.org/10.1039/9781847557889). Neither cited passage proves
the normalized-error limit for independently positive coefficients; it is stated here as a target
of the model, not a formula quoted from Fig. 1. -/
public theorem_wanted butler_volmer_tafel_asymptotes {j₀ αₐ α_c f : ℝ} {n : ℕ}
    (hj : 0 < j₀) (ha : 0 < αₐ) (hc : 0 < α_c) (hn : 1 ≤ n) (hf : 0 < f) :
    let j : ℝ → ℝ := netCurrentDensity j₀ αₐ α_c (n : ℝ) f
    let L : ℝ → ℝ := fun η => Real.log (|j η| / j₀)
    let a : ℝ := αₐ * (n : ℝ) * f
    let c : ℝ := α_c * (n : ℝ) * f
    let k : ℝ := (αₐ + α_c) * (n : ℝ) * f
    let anodicLine : ℝ → ℝ := fun ℓ => ℓ / a
    let cathodicLine : ℝ → ℝ := fun ℓ => -ℓ / c
    let deviation : ℝ → ℝ := fun η => |η - anodicLine (L η)|
    (∀ η : ℝ, (0 < j η ↔ 0 < η) ∧ (j η < 0 ↔ η < 0)) ∧
    Tendsto (fun η => η - Real.log (j η / j₀) / a) atTop (𝓝 0) ∧
    Tendsto (fun η => η + Real.log (-j η / j₀) / c) atBot (𝓝 0) ∧
    (∀ η : ℝ, (0 < η → L η = Real.log (j η / j₀)) ∧
      (η < 0 → L η = Real.log (-j η / j₀))) ∧
    (∀ ℓ : ℝ, HasDerivAt anodicLine (1 / a) ℓ ∧
      HasDerivAt cathodicLine (-(1 / c)) ℓ) ∧
    0 < 1 / a ∧ -(1 / c) < 0 ∧
    anodicLine 0 = 0 ∧ cathodicLine 0 = 0 ∧
    (∀ J : ℝ, 0 < J →
      (anodicLine (Real.log (J / j₀)) = 0 ↔ J = j₀) ∧
      (cathodicLine (Real.log (J / j₀)) = 0 ↔ J = j₀)) ∧
    j 0 = 0 ∧
    (∀ η : ℝ, 0 < η → deviation η = |Real.log (1 - Real.exp (-(k * η)))| / a) ∧
    Tendsto (fun η => deviation η / Real.exp (-(k * η))) atTop (𝓝 (1 / a))

end WantedExt.Chemistry
