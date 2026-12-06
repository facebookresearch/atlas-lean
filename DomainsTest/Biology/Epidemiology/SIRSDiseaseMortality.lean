/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SIRSDiseaseMortality

/-!
# Tests for the Lyapunov function of the normalized SIRS model with disease mortality

Witnesses for `lyapunov_function`:

* the birth rate `θ = 1`, natural death rate `ζ = 1/2`, recovery rate `γ = 2`, waning-immunity
  rate `ψ = 2` and disease death rate `δ = 1` give `σ = 4` and `ω = 3`; with the transmission
  rate `𝓑 = 35` they satisfy the hypotheses `θ ≥ 0`, `0 < δ < γ`, `δ < ω` and `σ < 𝓑`;
* there `b = 203`, `Δ = 169²`, and the formulas give the endemic equilibrium `Î = 1/2`,
  `R̂ = 2/5`, which solves both equilibrium equations, with weight `a = 175/12`; the constant pair
  `(1/2, 2/5)` is a solution of the model, and `V` vanishes there;
* the orbital identity at `(I, R) = (1/4, 1/5)`: both sides equal `-179/48`, and
  `orbital_identity` gives their equality;
* from `(1/4, 1/5)` there is a solution, and every solution from there converges to `(1/2, 2/5)`;
* with the parameters of the source's Example 1 (`θ = ζ = 0`, `γ = 1/10`, `ψ = 11/1000`,
  `δ = 1/200`, so `σ = 21/200` and `ω = 11/1000`) and `𝓑 = 17/100`, the hypotheses hold, and the
  rate of `R` at `(1, 1)` is `γ + δ - ω = 47/500 > 0`.
-/

open Filter Set
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.SIRSDiseaseMortality

open Domains.Biology.Epidemiology.SIRSDiseaseMortality

-- The parameters `θ = 1`, `ζ = 1/2`, `γ = 2`, `ψ = 2`, `δ = 1`.
private noncomputable def sirsParams : Parameters := ⟨1, 1 / 2, 2, 2, 1⟩

-- `σ = 4` for these parameters.
private theorem sirsParams_σ : sirsParams.σ = 4 := by
  norm_num [Parameters.σ, Parameters.g, sirsParams]

-- `ω = 3` for these parameters.
private theorem sirsParams_ω : sirsParams.ω = 3 := by
  norm_num [Parameters.ω, Parameters.g, sirsParams]

/-- The parameters and `𝓑 = 35` satisfy the hypotheses of `lyapunov_function`. -/
example : 0 ≤ sirsParams.θ ∧ 0 < sirsParams.δ ∧ sirsParams.δ < sirsParams.ω ∧
    sirsParams.δ < sirsParams.γ ∧ sirsParams.σ < 35 := by
  rw [sirsParams_σ, sirsParams_ω]
  norm_num [sirsParams]

-- `Δ = 169²` at `𝓑 = 35`.
private theorem sirsParams_discriminant : discriminant sirsParams 35 = 169 ^ 2 := by
  rw [discriminant, bCoeff, sirsParams_σ, sirsParams_ω]
  norm_num [discrim, sirsParams]

-- `Î = 1/2` at `𝓑 = 35`.
private theorem sirsParams_endemicI : endemicI sirsParams 35 = 1 / 2 := by
  rw [endemicI, sirsParams_discriminant, Real.sqrt_sq (by norm_num), bCoeff, sirsParams_σ,
    sirsParams_ω]
  norm_num [sirsParams]

-- `R̂ = 2/5` at `𝓑 = 35`.
private theorem sirsParams_endemicR : endemicR sirsParams 35 = 2 / 5 := by
  rw [endemicR, sirsParams_endemicI, sirsParams_σ]
  norm_num [sirsParams]

/-- `b = 203` at `𝓑 = 35`. -/
example : bCoeff sirsParams 35 = 203 := by
  rw [bCoeff, sirsParams_σ, sirsParams_ω]
  norm_num [sirsParams]

/-- The endemic equilibrium `(1/2, 2/5)` solves `𝓑 - σ = 𝓑 (I + R) - δ I` and
`0 = γ I - ω R + δ R I`, and `Î + R̂ = 9/10`. -/
example : (35 : ℝ) - sirsParams.σ = 35 * (endemicI sirsParams 35 + endemicR sirsParams 35) -
      sirsParams.δ * endemicI sirsParams 35 ∧
    0 = sirsParams.γ * endemicI sirsParams 35 - sirsParams.ω * endemicR sirsParams 35 +
      sirsParams.δ * endemicR sirsParams 35 * endemicI sirsParams 35 ∧
    endemicI sirsParams 35 + endemicR sirsParams 35 = 9 / 10 := by
  rw [sirsParams_endemicI, sirsParams_endemicR, sirsParams_σ, sirsParams_ω]
  norm_num [sirsParams]

-- The weight `a = 175/12` at `𝓑 = 35`.
private theorem sirsParams_lyapunovWeight : lyapunovWeight sirsParams 35 = 175 / 12 := by
  rw [lyapunovWeight, sirsParams_endemicR]
  norm_num [sirsParams]

/-- The Lyapunov function vanishes at the endemic equilibrium. -/
example : lyapunov sirsParams 35 (1 / 2) (2 / 5) = 0 := by
  rw [lyapunov, sirsParams_endemicI, sirsParams_endemicR]
  norm_num

/-- The constant pair at the endemic equilibrium is a solution of the model at `𝓑 = 35`. -/
example : IsSolution sirsParams 35 (fun _ => 1 / 2) (fun _ => 2 / 5) := by
  refine ⟨fun t _ => ?_, fun t _ => ?_⟩
  · convert hasDerivWithinAt_const t (Ici 0) (1 / 2 : ℝ) using 1
    rw [sirsParams_σ]
    norm_num [sirsParams]
  · convert hasDerivWithinAt_const t (Ici 0) (2 / 5 : ℝ) using 1
    rw [sirsParams_ω]
    norm_num [sirsParams]

/-- The orbital identity at `(I, R) = (1/4, 1/5)`, `𝓑 = 35`: with `Î = 1/2`, `R̂ = 2/5` and
`a = 175/12`, both `(1 - Î / I) I' + a (R - R̂) R'` and `-(𝓑 - δ) (I - Î)² - a (ω - δ I) (R - R̂)²`
equal `-179/48`. -/
example :
    (1 - endemicI sirsParams 35 / (1 / 4)) *
        ((35 * (1 - 1 / 4 - 1 / 5) + sirsParams.δ * (1 / 4) - sirsParams.σ) * (1 / 4)) +
      lyapunovWeight sirsParams 35 * (1 / 5 - endemicR sirsParams 35) *
        (sirsParams.γ * (1 / 4) - sirsParams.ω * (1 / 5) + sirsParams.δ * (1 / 5) * (1 / 4)) =
      -179 / 48 ∧
    -(35 - sirsParams.δ) * (1 / 4 - endemicI sirsParams 35) ^ 2 -
        lyapunovWeight sirsParams 35 * (sirsParams.ω - sirsParams.δ * (1 / 4)) *
          (1 / 5 - endemicR sirsParams 35) ^ 2 =
      -179 / 48 := by
  rw [sirsParams_endemicI, sirsParams_endemicR, sirsParams_lyapunovWeight, sirsParams_σ,
    sirsParams_ω]
  norm_num [sirsParams]

/-- `orbital_identity` at the same point gives the same equality. -/
example :
    (1 - endemicI sirsParams 35 / (1 / 4)) *
        ((35 * (1 - 1 / 4 - 1 / 5) + sirsParams.δ * (1 / 4) - sirsParams.σ) * (1 / 4)) +
      35 / (sirsParams.γ + sirsParams.δ * endemicR sirsParams 35) *
        (1 / 5 - endemicR sirsParams 35) *
        (sirsParams.γ * (1 / 4) - sirsParams.ω * (1 / 5) + sirsParams.δ * (1 / 5) * (1 / 4)) =
      -(35 - sirsParams.δ) * (1 / 4 - endemicI sirsParams 35) ^ 2 -
        35 / (sirsParams.γ + sirsParams.δ * endemicR sirsParams 35) *
          (sirsParams.ω - sirsParams.δ * (1 / 4)) * (1 / 5 - endemicR sirsParams 35) ^ 2 := by
  have h1 : (35 : ℝ) - sirsParams.σ =
      35 * (endemicI sirsParams 35 + endemicR sirsParams 35) -
        sirsParams.δ * endemicI sirsParams 35 := by
    rw [sirsParams_endemicI, sirsParams_endemicR, sirsParams_σ]
    norm_num [sirsParams]
  have h2 : 0 = sirsParams.γ * endemicI sirsParams 35 - sirsParams.ω * endemicR sirsParams 35 +
      sirsParams.δ * endemicR sirsParams 35 * endemicI sirsParams 35 := by
    rw [sirsParams_endemicI, sirsParams_endemicR, sirsParams_ω]
    norm_num [sirsParams]
  have hden : sirsParams.γ + sirsParams.δ * endemicR sirsParams 35 ≠ 0 := by
    rw [sirsParams_endemicR]
    norm_num [sirsParams]
  exact orbital_identity h1 h2 hden (by norm_num)

/-- From `lyapunov_function`: a solution starts at `(1/4, 1/5)`, and every solution starting there
converges to the endemic equilibrium `(1/2, 2/5)`. -/
example : (∃ I R : ℝ → ℝ, IsSolution sirsParams 35 I R ∧ I 0 = 1 / 4 ∧ R 0 = 1 / 5) ∧
    ∀ I R : ℝ → ℝ, IsSolution sirsParams 35 I R → I 0 = 1 / 4 → R 0 = 1 / 5 →
      Tendsto (fun t => (I t, R t)) atTop (𝓝 (1 / 2, 2 / 5)) := by
  have hσ := sirsParams_σ
  have hω := sirsParams_ω
  obtain ⟨-, -, -, hex, -, hconv⟩ := lyapunov_function sirsParams (by norm_num [sirsParams])
    (by norm_num [sirsParams]) (by rw [hω]; norm_num [sirsParams]) (by norm_num [sirsParams])
    (𝓑 := 35) (by rw [hσ]; norm_num)
  refine ⟨hex _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fun I R h hI hR => ?_⟩
  have := hconv I R h (by rw [hI]; norm_num) (by rw [hI]; norm_num) (by rw [hR]; norm_num)
    (by rw [hR]; norm_num)
  rwa [sirsParams_endemicI, sirsParams_endemicR] at this

-- The parameters of the source's Example 1: `θ = ζ = 0`, `γ = 1/10`, `ψ = 11/1000`, `δ = 1/200`.
private noncomputable def exampleOneParams : Parameters := ⟨0, 0, 1 / 10, 11 / 1000, 1 / 200⟩

/-- With the source's Example 1 parameters, `σ = 21/200` and `ω = 11/1000`, the hypotheses of
`lyapunov_function` hold at `𝓑 = 17/100`, and the rate `γ I - ω R + δ R I` of `R` at `(1, 1)` is
`47/500`, which is positive. -/
example : exampleOneParams.σ = 21 / 200 ∧ exampleOneParams.ω = 11 / 1000 ∧
    (0 ≤ exampleOneParams.θ ∧ 0 < exampleOneParams.δ ∧ exampleOneParams.δ < exampleOneParams.ω ∧
      exampleOneParams.δ < exampleOneParams.γ ∧ exampleOneParams.σ < 17 / 100) ∧
    exampleOneParams.γ * 1 - exampleOneParams.ω * 1 + exampleOneParams.δ * 1 * 1 = 47 / 500 := by
  norm_num [Parameters.σ, Parameters.ω, Parameters.g, exampleOneParams]

end DomainsTest.Biology.Epidemiology.SIRSDiseaseMortality
