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

namespace WantedExt.Biology.HomeQuarantineControlReproductionNumberWanted

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- New-infection matrix at susceptible level `s`, in compartment order `(E, A, I)`.
Exposed individuals are not infectious, and diagnosed individuals are isolated. -/
def newInfectionMatrix (β θ s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, β * θ * s, β * s;
     0, 0, 0;
     0, 0, 0]

/-- Transfer matrix in compartment order `(E, A, I)`, with symptomatic fraction `ρ`,
latency-exit rate `σ`, diagnosis rates `εA, εI`, recovery rates `γA, γI`, and death rate `dI`. -/
def transferMatrix (σ ρ εA γA γI dI εI : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![σ, 0, 0;
     -σ * (1 - ρ), εA + γA, 0;
     -σ * ρ, 0, γI + dI + εI]

/-- The control reproduction number of the home-quarantine model is the spectral radius
of `F * V⁻¹`, with `F = newInfectionMatrix β θ S₀` and
`V = transferMatrix σ ρ εA γA γI dI εI`. At an infection-free state with `S₀ > 0`, it equals
`(β * θ * (1 - ρ) / (εA + γA) + β * ρ / (γI + dI + εI)) * S₀`.
Replacing `S₀` by the nonnegative susceptible population `S t` gives the effective control
reproduction number for every `t ≥ 0`. `R0` uses the complexification of `F * V⁻¹`.

All model rates are positive constants, with `0 < θ < 1` and `0 < ρ < 1`. The quarantine
and release rates `p, releaseRate` and the diagnosed recovery and death rates `γD, dD` are retained
among the assumptions, although they do not enter these infected-compartment matrices.
The effective-number clause assumes the source's nonnegative population interpretation.

Sources: J. Jia, J. Ding, S. Liu, G. Liao, J. Li, B. Duan, G. Wang and R. Zhang,
"Modeling the control of COVID-19: impact of policy interventions and meteorological factors",
Electronic Journal of Differential Equations 2020, No. 23, Section 2.1, assumption (1)
and equations (2.1)–(2.3), https://doi.org/10.58997/ejde.2020.23;
P. van den Driessche and J. Watmough, "Reproduction numbers and sub-threshold endemic
equilibria for compartmental models of disease transmission", Mathematical Biosciences
180 (2002), 29–48, https://doi.org/10.1016/S0025-5564(02)00108-6. -/
public theorem_wanted controlReproductionNumber_eq
    (β θ p releaseRate σ ρ εA εI γA γI γD dI dD S₀ : ℝ)
    (hβ : 0 < β) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hp : 0 < p) (hRelease : 0 < releaseRate) (hσ : 0 < σ) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hεA : 0 < εA) (hεI : 0 < εI)
    (hγA : 0 < γA) (hγI : 0 < γI) (hγD : 0 < γD)
    (hdI : 0 < dI) (hdD : 0 < dD) (hS₀ : 0 < S₀)
    (S : ℝ → ℝ) (hS : ∀ t, 0 ≤ t → 0 ≤ S t) :
    R0 (newInfectionMatrix β θ S₀) (transferMatrix σ ρ εA γA γI dI εI) =
        (β * θ * (1 - ρ) / (εA + γA) + β * ρ / (γI + dI + εI)) * S₀ ∧
      ∀ t : ℝ, 0 ≤ t →
        R0 (newInfectionMatrix β θ (S t)) (transferMatrix σ ρ εA γA γI dI εI) =
          (β * θ * (1 - ρ) / (εA + γA) + β * ρ / (γI + dI + εI)) * S t

end WantedExt.Biology.HomeQuarantineControlReproductionNumberWanted
