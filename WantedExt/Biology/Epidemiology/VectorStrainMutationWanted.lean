/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Strain-specific reproduction numbers under one-way mutation in the vector

A host–vector model of a pathogen with a non-mutant strain `1` and a mutant strain `2`, where
strain `1` mutates into strain `2` only inside mosquitoes, irreversibly, at rate `δ ≥ 0`
(Feng, Huo, Tang, Tang, Wang and Wu 2019, system (1)). Mosquitoes are susceptible (`S_M`),
exposed (`E_M1`, `E_M2`) or infectious (`I_M1`, `I_M2`); humans are susceptible (`S_H`), exposed
(`E_Hj`), infectious asymptomatic (`I^N_Hj`) or symptomatic (`I_Hj`), and recovered (`R_Hj`),
immune to both strains. The state is ordered as the source orders its equilibria:

`(S_M, E_M1, I_M1, E_M2, I_M2, S_H, E_H1, I^N_H1, I_H1, R_H1, E_H2, I^N_H2, I_H2, R_H2)`,

and the infected compartments of the next-generation matrix as the source orders them:

`(E_M1, I_M1, E_M2, I_M2, E_H1, I^N_H1, I_H1, E_H2, I^N_H2, I_H2)`.

`strain_reproduction_numbers` states the disease-free equilibrium, the characteristic
polynomial of the next-generation matrix `F V⁻¹`, `R₀ = max {R₀₁, R₀₂}`, the local threshold at
the disease-free equilibrium, the single-strain equilibria, and the dependence of `R₀₁` and
`R₀₂` on `δ`.

Source: X. Feng, X. Huo, B. Tang, S. Tang, K. Wang and J. Wu, *Modelling and Analyzing Virus
Mutation Dynamics of Chikungunya Outbreaks*, Scientific Reports 9 (2019), 2860,
https://doi.org/10.1038/s41598-019-38792-4, system (1), the matrices `F` and `V` of (2), the
characteristic equation of `F V⁻¹` and the reproduction numbers after it, and Theorem 2.1.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.VectorStrainMutationWanted

open Filter Topology Polynomial
open MathlibExt.Analysis.ODE (IsForwardSolution IsLyapunovStable)

noncomputable section

/-- **Parameters of the model**: mosquito recruitment `Λ_M` and death `μ_M` rates, the biting
rate `b`, the per-bite transmission probabilities `β_H1M`, `β_H2M` (human to mosquito) and
`β_M1H`, `β_M2H` (mosquito to human) of the two strains, the rates `γ_M1`, `γ_M2` at which
exposed mosquitoes become infectious, the mutation rate `δ`, human recruitment `Λ_H` and death
`μ_H` rates, the rate `γ_H` at which exposed humans become infectious, the symptomatic fraction
`φ` and the recovery rate `q`. -/
structure Params where
  /-- Mosquito recruitment rate `Λ_M`. -/
  ΛM : ℝ
  /-- Mosquito death rate `μ_M`. -/
  μM : ℝ
  /-- Biting rate `b`. -/
  b : ℝ
  /-- Transmission probability `β_H1M` of strain `1` from humans to mosquitoes. -/
  βH1M : ℝ
  /-- Transmission probability `β_H2M` of strain `2` from humans to mosquitoes. -/
  βH2M : ℝ
  /-- Transmission probability `β_M1H` of strain `1` from mosquitoes to humans. -/
  βM1H : ℝ
  /-- Transmission probability `β_M2H` of strain `2` from mosquitoes to humans. -/
  βM2H : ℝ
  /-- Rate `γ_M1` at which mosquitoes exposed to strain `1` become infectious. -/
  γM1 : ℝ
  /-- Rate `γ_M2` at which mosquitoes exposed to strain `2` become infectious. -/
  γM2 : ℝ
  /-- Rate `δ` at which strain `1` mutates into strain `2` in mosquitoes. -/
  δ : ℝ
  /-- Human recruitment rate `Λ_H`. -/
  ΛH : ℝ
  /-- Human death rate `μ_H`. -/
  μH : ℝ
  /-- Rate `γ_H` at which exposed humans become infectious. -/
  γH : ℝ
  /-- Fraction `φ` of infections that are symptomatic. -/
  φ : ℝ
  /-- Recovery rate `q` of infectious humans. -/
  q : ℝ

namespace Params

/-- The parameter conditions: every rate and transmission probability is positive, the
mutation rate is nonnegative (`δ = 0` is the model without mutation) and the symptomatic
fraction lies in `[0, 1]`. The source takes nonnegative parameters; its Table 1 gives positive
ranges for the parameters it lists, except `δ ∈ [0, 1]`. -/
structure Admissible (P : Params) : Prop where
  ΛM_pos : 0 < P.ΛM
  μM_pos : 0 < P.μM
  b_pos : 0 < P.b
  βH1M_pos : 0 < P.βH1M
  βH2M_pos : 0 < P.βH2M
  βM1H_pos : 0 < P.βM1H
  βM2H_pos : 0 < P.βM2H
  γM1_pos : 0 < P.γM1
  γM2_pos : 0 < P.γM2
  δ_nonneg : 0 ≤ P.δ
  ΛH_pos : 0 < P.ΛH
  μH_pos : 0 < P.μH
  γH_pos : 0 < P.γH
  φ_nonneg : 0 ≤ P.φ
  φ_le_one : P.φ ≤ 1
  q_pos : 0 < P.q

/-- The same parameters with mutation rate `d` in place of `δ`. -/
def withDelta (P : Params) (d : ℝ) : Params :=
  { P with δ := d }

/-- The total human population
`N_H = S_H + E_H1 + I^N_H1 + I_H1 + R_H1 + E_H2 + I^N_H2 + I_H2 + R_H2` of a state. -/
def humanTotal (x : Fin 14 → ℝ) : ℝ :=
  x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11 + x 12 + x 13

/-- **Vector field of the model.** For the state
`x = (S_M, E_M1, I_M1, E_M2, I_M2, S_H, E_H1, I^N_H1, I_H1, R_H1, E_H2, I^N_H2, I_H2, R_H2)`
and `N_H` the total human population, the right-hand side of
`S_M' = Λ_M - b β_H1M S_M (I^N_H1 + I_H1) / N_H - b β_H2M S_M (I^N_H2 + I_H2) / N_H - μ_M S_M`,
`E_M1' = b β_H1M S_M (I^N_H1 + I_H1) / N_H - (γ_M1 + μ_M + δ) E_M1`,
`I_M1' = γ_M1 E_M1 - (μ_M + δ) I_M1`,
`E_M2' = b β_H2M S_M (I^N_H2 + I_H2) / N_H - (γ_M2 + μ_M) E_M2 + δ E_M1`,
`I_M2' = γ_M2 E_M2 - μ_M I_M2 + δ I_M1`,
`S_H' = Λ_H - b β_M1H S_H I_M1 / N_H - b β_M2H S_H I_M2 / N_H - μ_H S_H`,
and, for each strain `j`,
`E_Hj' = b β_MjH S_H I_Mj / N_H - (γ_H + μ_H) E_Hj`,
`I^N_Hj' = (1 - φ) γ_H E_Hj - (q + μ_H) I^N_Hj`, `I_Hj' = φ γ_H E_Hj - (q + μ_H) I_Hj`,
`R_Hj' = q (I^N_Hj + I_Hj) - μ_H R_Hj`.
This is the source's system (1), except that its equation for `R_H1` prints the strain-`2`
compartments `q (I^N_H2 + I_H2)` as the inflow, a misprint: humans recovering from strain `1`
enter `R_H1`. Division by `N_H` follows Lean's convention `a / 0 = 0` where `N_H = 0`. -/
def field (P : Params) (x : Fin 14 → ℝ) : Fin 14 → ℝ :=
  ![P.ΛM - P.b * P.βH1M * x 0 * (x 7 + x 8) / humanTotal x
      - P.b * P.βH2M * x 0 * (x 11 + x 12) / humanTotal x - P.μM * x 0,
    P.b * P.βH1M * x 0 * (x 7 + x 8) / humanTotal x - (P.γM1 + P.μM + P.δ) * x 1,
    P.γM1 * x 1 - (P.μM + P.δ) * x 2,
    P.b * P.βH2M * x 0 * (x 11 + x 12) / humanTotal x - (P.γM2 + P.μM) * x 3 + P.δ * x 1,
    P.γM2 * x 3 - P.μM * x 4 + P.δ * x 2,
    P.ΛH - P.b * P.βM1H * x 5 * x 2 / humanTotal x - P.b * P.βM2H * x 5 * x 4 / humanTotal x
      - P.μH * x 5,
    P.b * P.βM1H * x 5 * x 2 / humanTotal x - (P.γH + P.μH) * x 6,
    (1 - P.φ) * P.γH * x 6 - (P.q + P.μH) * x 7,
    P.φ * P.γH * x 6 - (P.q + P.μH) * x 8,
    P.q * (x 7 + x 8) - P.μH * x 9,
    P.b * P.βM2H * x 5 * x 4 / humanTotal x - (P.γH + P.μH) * x 10,
    (1 - P.φ) * P.γH * x 10 - (P.q + P.μH) * x 11,
    P.φ * P.γH * x 10 - (P.q + P.μH) * x 12,
    P.q * (x 11 + x 12) - P.μH * x 13]

/-- The **disease-free equilibrium** `S_M = Λ_M / μ_M`, `S_H = N_H = Λ_H / μ_H`, with every
other compartment `0`. -/
def diseaseFree (P : Params) : Fin 14 → ℝ :=
  ![P.ΛM / P.μM, 0, 0, 0, 0, P.ΛH / P.μH, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The ratio `S_M / N_H = (Λ_M / μ_M) / (Λ_H / μ_H)` of susceptible mosquitoes to humans at
the disease-free equilibrium. -/
def vectorHostRatio (P : Params) : ℝ :=
  P.ΛM / P.μM / (P.ΛH / P.μH)

/-- The **new-infection matrix `F`** of (2): the Jacobian at the disease-free equilibrium of
the new-infection terms, in the order `(E_M1, I_M1, E_M2, I_M2, E_H1, I^N_H1, I_H1, E_H2,
I^N_H2, I_H2)`. Mosquitoes acquire strain `j` from `I^N_Hj` and `I_Hj` at rate
`b β_HjM S_M / N_H` each, and humans acquire it from `I_Mj` at rate `b β_MjH`, since
`S_H = N_H` there. -/
def newInfection (P : Params) : Matrix (Fin 10) (Fin 10) ℝ :=
  let s := P.vectorHostRatio
  !![0, 0, 0, 0, 0, P.b * P.βH1M * s, P.b * P.βH1M * s, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, P.b * P.βH2M * s, P.b * P.βH2M * s;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, P.b * P.βM1H, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, P.b * P.βM2H, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The **transfer matrix `V`** of (2): the Jacobian at the disease-free equilibrium of the
other transfers out of and between the infected compartments, in the same order, with the exit
rates on the diagonal and the inflows from progression and mutation negated. -/
def transfer (P : Params) : Matrix (Fin 10) (Fin 10) ℝ :=
  !![P.γM1 + P.μM + P.δ, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -P.γM1, P.μM + P.δ, 0, 0, 0, 0, 0, 0, 0, 0;
    -P.δ, 0, P.γM2 + P.μM, 0, 0, 0, 0, 0, 0, 0;
    0, -P.δ, -P.γM2, P.μM, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, P.γH + P.μH, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -((1 - P.φ) * P.γH), P.q + P.μH, 0, 0, 0, 0;
    0, 0, 0, 0, -(P.φ * P.γH), 0, P.q + P.μH, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, P.γH + P.μH, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -((1 - P.φ) * P.γH), P.q + P.μH, 0;
    0, 0, 0, 0, 0, 0, 0, -(P.φ * P.γH), 0, P.q + P.μH]

/-- The **basic reproduction number** `R₀ = ρ(F V⁻¹)`, the spectral radius of the
next-generation matrix (`NextGenerationMatrix.R0`). -/
def R0 (P : Params) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 P.newInfection P.transfer

/-- The **reproduction number of the non-mutant strain**
`R₀₁ = √(b² β_H1M β_M1H γ_H γ_M1 Λ_M μ_H /
(Λ_H μ_M (δ + μ_M) (q + μ_H) (γ_H + μ_H) (δ + γ_M1 + μ_M)))`. -/
def R01 (P : Params) : ℝ :=
  Real.sqrt (P.b ^ 2 * P.βH1M * P.βM1H * P.γH * P.γM1 * P.ΛM * P.μH /
    (P.ΛH * P.μM * (P.δ + P.μM) * (P.q + P.μH) * (P.γH + P.μH) * (P.δ + P.γM1 + P.μM)))

/-- The **reproduction number of the mutant strain**
`R₀₂ = √(b² β_H2M β_M2H γ_H γ_M2 Λ_M μ_H / (Λ_H μ_M² (q + μ_H) (γ_H + μ_H) (γ_M2 + μ_M)))`. -/
def R02 (P : Params) : ℝ :=
  Real.sqrt (P.b ^ 2 * P.βH2M * P.βM2H * P.γH * P.γM2 * P.ΛM * P.μH /
    (P.ΛH * P.μM ^ 2 * (P.q + P.μH) * (P.γH + P.μH) * (P.γM2 + P.μM)))

/-- The infected compartments of strain `1` in the state: `E_M1, I_M1, E_H1, I^N_H1, I_H1`. -/
def strain1 : Finset (Fin 14) :=
  {1, 2, 6, 7, 8}

/-- The infected compartments of strain `2` in the state: `E_M2, I_M2, E_H2, I^N_H2, I_H2`. -/
def strain2 : Finset (Fin 14) :=
  {3, 4, 10, 11, 12}

/-- A state **carries only strain `1`**: some infected compartment of strain `1` is nonzero and
every infected compartment of strain `2` is zero. -/
def CarriesOnlyStrain1 (x : Fin 14 → ℝ) : Prop :=
  (∃ i ∈ strain1, x i ≠ 0) ∧ ∀ i ∈ strain2, x i = 0

/-- A state **carries only strain `2`**: some infected compartment of strain `2` is nonzero and
every infected compartment of strain `1` is zero. -/
def CarriesOnlyStrain2 (x : Fin 14 → ℝ) : Prop :=
  (∃ i ∈ strain2, x i ≠ 0) ∧ ∀ i ∈ strain1, x i = 0

end Params

open Params

/-- **Strain-specific reproduction numbers under one-way mutation in the vector.** For positive
rates and transmission probabilities, a mutation rate `δ ≥ 0` and a symptomatic fraction
`φ ∈ [0, 1]`:

1. `(Λ_M / μ_M, 0, 0, 0, 0, Λ_H / μ_H, 0, …, 0)` is an equilibrium.
2. The next-generation matrix `F V⁻¹` has characteristic polynomial
   `λ⁶ (λ² - R₀₂²) (λ² - R₀₁²)`, and `R₀ = ρ(F V⁻¹) = max {R₀₁, R₀₂}`, with
   `R₀₁ = √(b² β_H1M β_M1H γ_H γ_M1 Λ_M μ_H /
   (Λ_H μ_M (δ + μ_M) (q + μ_H) (γ_H + μ_H) (δ + γ_M1 + μ_M)))` and
   `R₀₂ = √(b² β_H2M β_M2H γ_H γ_M2 Λ_M μ_H / (Λ_H μ_M² (q + μ_H) (γ_H + μ_H) (γ_M2 + μ_M)))`.
3. If `R₀ < 1`, the disease-free equilibrium is locally asymptotically stable: it is Lyapunov
   stable, and every forward solution starting close enough to it tends to it. If `R₀ > 1`, it
   is unstable: not Lyapunov stable. Forward solutions are those of
   `MathlibExt.Analysis.ODE.IsForwardSolution`, defined for all `t ≥ 0`.
4. If `R₀₂ > 1`, there is an equilibrium with nonnegative compartments that carries only the
   mutant strain `2`.
5. If `δ = 0` and `R₀₁ > 1`, there is an equilibrium with nonnegative compartments that carries
   only the non-mutant strain `1`.
6. If `δ > 0`, no equilibrium carries only strain `1`.
7. `R₀₁` is strictly decreasing in `δ ≥ 0`, and `R₀₂` does not depend on `δ` (its formula does
   not involve `δ`).

Source: Feng et al. (2019), https://doi.org/10.1038/s41598-019-38792-4, system (1), the
matrices (2), the characteristic equation of `F V⁻¹`, the reproduction numbers and the threshold
statement after it, and Theorem 2.1. The source's Theorem 2.1 asserts the non-mutant equilibrium
whenever `R₀₁ > 1`, for every `δ`; item 5 is its case `δ = 0`. The source does not prove
item 6: at an equilibrium whose strain-`2` compartments vanish, the equations for `E_M2` and
`I_M2` reduce to `δ E_M1 = 0` and `δ I_M1 = 0`, and then those for `E_H1`, `I^N_H1` and `I_H1`
make these zero too, so for `δ > 0` no equilibrium carries only strain `1`. -/
theorem_wanted strain_reproduction_numbers (P : Params) (hP : P.Admissible) :
    P.field P.diseaseFree = 0 ∧
    (P.newInfection * P.transfer⁻¹).charpoly =
      X ^ 6 * (X ^ 2 - C (P.R02 ^ 2)) * (X ^ 2 - C (P.R01 ^ 2)) ∧
    P.R0 = max P.R01 P.R02 ∧
    (P.R0 < 1 →
      IsLyapunovStable P.field P.diseaseFree ∧
        ∃ r > 0, ∀ x : ℝ → Fin 14 → ℝ, IsForwardSolution P.field x →
          ‖x 0 - P.diseaseFree‖ < r → Tendsto x atTop (𝓝 P.diseaseFree)) ∧
    (1 < P.R0 → ¬ IsLyapunovStable P.field P.diseaseFree) ∧
    (1 < P.R02 → ∃ x : Fin 14 → ℝ, (∀ i, 0 ≤ x i) ∧ P.field x = 0 ∧ CarriesOnlyStrain2 x) ∧
    (P.δ = 0 → 1 < P.R01 →
      ∃ x : Fin 14 → ℝ, (∀ i, 0 ≤ x i) ∧ P.field x = 0 ∧ CarriesOnlyStrain1 x) ∧
    (0 < P.δ → ∀ x : Fin 14 → ℝ, P.field x = 0 → ¬ CarriesOnlyStrain1 x) ∧
    StrictAntiOn (fun d => (P.withDelta d).R01) (Set.Ici 0) ∧
    ∀ d, (P.withDelta d).R02 = P.R02

end

end WantedExt.Biology.Epidemiology.VectorStrainMutationWanted
