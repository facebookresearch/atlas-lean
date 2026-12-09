/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace WantedExt.Biology.OpioidUseDisorderReproductionWanted

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open scoped NNReal

/-- Nonnegative recruitment, transmission, mortality, treatment, recovery and relapse
rates, and the treatment saturation constant, in the illicit opioid use disorder model. -/
structure Parameters where
  Λ : ℝ≥0
  β : ℝ≥0
  μ : ℝ≥0
  δ : ℝ≥0
  η1 : ℝ≥0
  η2 : ℝ≥0
  η3 : ℝ≥0
  ω : ℝ≥0
  κ : ℝ≥0
  ρ : ℝ≥0
  α1 : ℝ≥0
  α2 : ℝ≥0
  ε : ℝ≥0

/-- The new-infection vector field `ℱ` in compartment order `(I, T, R, S)`:
`ℱ(I, T, R, S) = (β S I / N, 0, 0, 0)`, where `N = I + T + R + S`. -/
noncomputable def newInfectionField (p : Parameters) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let N := x 0 + x 1 + x 2 + x 3
  ![(p.β : ℝ) * x 3 * x 0 / N, 0, 0, 0]

/-- The net-transfer vector field `𝒱` in compartment order `(I, T, R, S)`, with components
`H + (ω + μ + δ) I - α1 R - α2 R I / N - κ T`, `(κ + ρ + μ) T - H`,
`(α1 + μ) R + α2 R I / N - ω I - ρ T` and `β S I / N + μ S - Λ`, where `N = S + I + T + R` and
`H = (η1 I + η2 (R / N) I + η3 (S / N) I) / (1 + ε T)`; the model is `x' = ℱ x - 𝒱 x`. -/
noncomputable def transferField (p : Parameters) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let I := x 0
  let T := x 1
  let R := x 2
  let S := x 3
  let N := S + I + T + R
  let H := ((p.η1 : ℝ) * I + p.η2 * (R / N) * I + p.η3 * (S / N) * I) /
    (1 + (p.ε : ℝ) * T)
  ![H + ((p.ω : ℝ) + p.μ + p.δ) * I - p.α1 * R - p.α2 * R * I / N - p.κ * T,
    ((p.κ : ℝ) + p.ρ + p.μ) * T - H,
    ((p.α1 : ℝ) + p.μ) * R + p.α2 * R * I / N - p.ω * I - p.ρ * T,
    (p.β : ℝ) * S * I / N + p.μ * S - p.Λ]

/-- The disorder-free equilibrium in `(I, T, R, S)` order. In `(S, I, T, R)` order
the same equilibrium is `(Λ / μ, 0, 0, 0)`. -/
noncomputable def disorderFreeEquilibrium (p : Parameters) : Fin 4 → ℝ :=
  ![0, 0, 0, (p.Λ : ℝ) / p.μ]

/-- The matrix `F = diag(β, 0, 0)`, with rows and columns in compartment order `(I, T, R)`.
As `reproductionNumber` states, it is the new-infection Jacobian at a positive disorder-free
equilibrium. Only `β S I / N` counts as a new infection. -/
def newInfectionMatrix (p : Parameters) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(p.β : ℝ), 0, 0]

/-- The matrix
`V = [[μ + δ + η1 + η3 + ω, -κ, -α1], [-(η1 + η3), κ + ρ + μ, 0], [-ω, -ρ, α1 + μ]]`,
with rows and columns in compartment order `(I, T, R)`. As `reproductionNumber` states, it is
the Jacobian of the net transfers other than new infections at a positive disorder-free
equilibrium. -/
def transferMatrix (p : Parameters) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(p.μ : ℝ) + p.δ + p.η1 + p.η3 + p.ω, -(p.κ : ℝ), -(p.α1 : ℝ);
     -((p.η1 : ℝ) + p.η3), (p.κ : ℝ) + p.ρ + p.μ, 0;
     -(p.ω : ℝ), -(p.ρ : ℝ), (p.α1 : ℝ) + p.μ]

/-- The basic reproduction number of the illicit opioid use disorder model with treatment
and relapse cycling is the spectral radius of `F V⁻¹`, with infected compartments `(I, T, R)`
and only `β S I / N` counted as new infections. The infected-coordinate derivatives of the
nonlinear fields `ℱ` and `𝒱`, holding `S = Λ / μ` fixed and evaluating at `(I, T, R) = 0`,
are the displayed matrices. It equals both the cycling expression
`(β / D) / (1 - r1 - r2 - r3)` and the rational expression below. It is independent of
contact-driven treatment `η2`, contact-driven relapse `α2`, and saturation `ε`; it is
nonincreasing in `η1`, `η3`, `ω`, and `δ`, and strictly increasing in `β`.

All rates are nonnegative by their types. Positive recruitment `Λ` and natural mortality
`μ` give a positive disorder-free population and make the linearization well-defined.
The decrease statements are non-strict to include zero transmission.

Source: S. Cole and S. Wirkus, "Modeling the dynamics of heroin and illicit opioid use disorder,
treatment, and recovery", Bulletin of Mathematical Biology 84 (2022), 48, models (1) and (6),
"Calculating the basic reproductive number", equations (7)–(8) and matrices `F`, `V`,
https://doi.org/10.1007/s11538-022-01002-w. -/
theorem_wanted reproductionNumber (p : Parameters) (hμ : 0 < p.μ) (hΛ : 0 < p.Λ) :
    let β : ℝ := p.β
    let μ : ℝ := p.μ
    let δ : ℝ := p.δ
    let η1 : ℝ := p.η1
    let η3 : ℝ := p.η3
    let ω : ℝ := p.ω
    let κ : ℝ := p.κ
    let ρ : ℝ := p.ρ
    let α1 : ℝ := p.α1
    let D := μ + δ + η1 + η3 + ω
    let b := κ + ρ + μ
    let c := α1 + μ
    let r1 := (η1 + η3) / D * (κ / b)
    let r2 := ω / D * (α1 / c)
    let r3 := (η1 + η3) / D * (ρ / b) * (α1 / c)
    let number := fun q : Parameters => R0 (newInfectionMatrix q) (transferMatrix q)
    HasFDerivAt
      (fun y : Fin 3 → ℝ => fun i : Fin 3 =>
        newInfectionField p ![y 0, y 1, y 2, disorderFreeEquilibrium p 3] i.castSucc)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix p))) 0 ∧
    HasFDerivAt
      (fun y : Fin 3 → ℝ => fun i : Fin 3 =>
        transferField p ![y 0, y 1, y 2, disorderFreeEquilibrium p 3] i.castSucc)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix p))) 0 ∧
    0 < D ∧ 0 < b ∧ 0 < c ∧ 0 < 1 - r1 - r2 - r3 ∧
    number p = β / D * (1 / (1 - r1 - r2 - r3)) ∧
    number p = β * b * c /
      (b * c * (μ + δ) + μ * ((η1 + η3) * (μ + ρ + α1) + ω * b)) ∧
    (∀ η2 α2 ε : ℝ≥0, number { p with η2 := η2, α2 := α2, ε := ε } = number p) ∧
    Antitone (fun η1 : ℝ≥0 => number { p with η1 := η1 }) ∧
    Antitone (fun η3 : ℝ≥0 => number { p with η3 := η3 }) ∧
    Antitone (fun ω : ℝ≥0 => number { p with ω := ω }) ∧
    Antitone (fun δ : ℝ≥0 => number { p with δ := δ }) ∧
    StrictMono (fun β : ℝ≥0 => number { p with β := β })

end WantedExt.Biology.OpioidUseDisorderReproductionWanted
