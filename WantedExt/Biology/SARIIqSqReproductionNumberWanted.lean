/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.NhdsWithin

/-! # Basic reproduction number of the SARIIqSq model -/

@[expose] public section

namespace WantedExt.Biology.SARIIqSqReproductionNumberWanted

open Filter Topology
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- New-infection matrix `F` of the SARIIqSq model at `S/N = 1`, with infected compartments
ordered `(A, I, I_q)`: `F = !![0, βs * (1 - ρs) * εs, 0; 0, 0, 0; 0, βs * ρs * εs, 0]`, where
`βs` is the transmission probability per contact, `εs` the contact rate and `ρs` the traced
fraction of exposed contacts. Only `I` generates infections: untraced infected contacts enter
`A`, and traced infected contacts enter `I_q` directly.

Source: K. Sarkar, S. Khajanchi and J. J. Nieto, "Modeling and forecasting the COVID-19
pandemic in India", Chaos, Solitons & Fractals (2020), Section 2.1,
https://doi.org/10.1016/j.chaos.2020.110049 (PMCID: PMC7321056). -/
def infectionMatrix (βs ρs εs : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, βs * (1 - ρs) * εs, 0;
     0, 0, 0;
     0, βs * ρs * εs, 0]

/-- Transfer matrix `V` of the SARIIqSq model with natural mortality `δ = 0`, in the order
`(A, I, I_q)`: `V = !![γa + ξa, 0, 0; -γa, γi + ξi, 0; 0, -γi, ξq]`, where `γa` is the
progression rate from `A` to `I`, `γi` the rate from `I` to `I_q`, and `ξa`, `ξi`, `ξq` the
recovery rates of `A`, `I` and `I_q`.

Source: K. Sarkar, S. Khajanchi and J. J. Nieto, "Modeling and forecasting the COVID-19
pandemic in India", Chaos, Solitons & Fractals (2020), Section 2.1,
https://doi.org/10.1016/j.chaos.2020.110049 (PMCID: PMC7321056). -/
def transferMatrix (γa γi ξa ξi ξq : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![γa + ξa, 0, 0;
     -γa, γi + ξi, 0;
     0, -γi, ξq]

/-- The SARIIqSq basic reproduction number is
`βs * (1 - ρs) * εs * γa / ((γa + ξa) * (γi + ξi))`, and tends to zero as the
tracing fraction approaches one through `[0, 1)`.

This is the infected-subsystem linearization with inflow `Λs = 0`, natural mortality
`δ = 0`, and infection-free state `S/N = 1`, `S_q = A = I = I_q = 0`.
Contact, progression, isolation and recovery rates are nonnegative. Positive total exit
rates from `A` and `I`, and positive recovery rate from `I_q`, ensure that the transfer
matrix is invertible; these regularity conditions are explicit here.

Source: K. Sarkar, S. Khajanchi and J. J. Nieto, "Modeling and forecasting the COVID-19
pandemic in India", Chaos, Solitons & Fractals (2020), Section 2, system (1), and
Section 2.1, Equation (3), https://doi.org/10.1016/j.chaos.2020.110049 (PMCID: PMC7321056). -/
theorem_wanted R0_eq_and_tendsto_perfect_tracing
    (βs ρs εs γa γi ξa ξi ξq : ℝ)
    (hβs_pos : 0 < βs) (hβs_le_one : βs ≤ 1)
    (hρs_nonneg : 0 ≤ ρs) (hρs_lt_one : ρs < 1)
    (hεs : 0 ≤ εs) (hγa : 0 ≤ γa) (hγi : 0 ≤ γi)
    (hξa : 0 ≤ ξa) (hξi : 0 ≤ ξi) (hξq : 0 < ξq)
    (hA_exit : 0 < γa + ξa) (hI_exit : 0 < γi + ξi) :
    R0 (infectionMatrix βs ρs εs) (transferMatrix γa γi ξa ξi ξq) =
      βs * (1 - ρs) * εs * γa / ((γa + ξa) * (γi + ξi)) ∧
    Tendsto
      (fun ρ : ℝ => R0 (infectionMatrix βs ρ εs) (transferMatrix γa γi ξa ξi ξq))
      (𝓝[Set.Ico (0 : ℝ) 1] 1) (𝓝 0)

end WantedExt.Biology.SARIIqSqReproductionNumberWanted
