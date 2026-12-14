/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.ConsumerResourceInvasion
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Reproduction and invasion numbers for dengue-Zika co-circulation -/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.DengueZikaCocirculationWanted

open Domains.Biology.Ecology.ConsumerResourceInvasion
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- Parameters of the dengue-Zika coinfection model: constant human and mosquito population
sizes `Nh`, `Nv`; human and mosquito birth/death rates `mu`, `muv`; mosquito-to-human
transmission rates `betaHd`, `betaHz`; human-to-mosquito transmission rates `betaVd`, `betaVz`;
the human-to-human sexual transmission rate `betaS` of Zika; recovery rates `gammaD`, `gammaZ`;
the factors `nuD`, `nuZ` by which a coinfected mosquito's dengue and Zika transmission rates are
modified; and the factors `kD`, `kZ` by which prior Zika (dengue) immunity multiplies the rate
at which a human acquires dengue (Zika), with values above `1` modelling antibody-dependent
enhancement. -/
structure Params where
  /-- Total human population. -/
  Nh : ℝ
  /-- Total female mosquito population. -/
  Nv : ℝ
  /-- Human birth and death rate. -/
  mu : ℝ
  /-- Mosquito birth and death rate. -/
  muv : ℝ
  /-- Mosquito-to-human dengue transmission rate. -/
  betaHd : ℝ
  /-- Mosquito-to-human Zika transmission rate. -/
  betaHz : ℝ
  /-- Human-to-mosquito dengue transmission rate. -/
  betaVd : ℝ
  /-- Human-to-mosquito Zika transmission rate. -/
  betaVz : ℝ
  /-- Human-to-human sexual Zika transmission rate. -/
  betaS : ℝ
  /-- Dengue recovery rate. -/
  gammaD : ℝ
  /-- Zika recovery rate. -/
  gammaZ : ℝ
  /-- Dengue transmission factor of coinfected mosquitoes. -/
  nuD : ℝ
  /-- Zika transmission factor of coinfected mosquitoes. -/
  nuZ : ℝ
  /-- Factor multiplying the dengue acquisition rate of humans immune to Zika. -/
  kD : ℝ
  /-- Factor multiplying the Zika acquisition rate of humans immune to dengue. -/
  kZ : ℝ

/-- Source-backed parameter conditions: positive population sizes and birth/death rates,
positive vector transmission rates, and nonnegative sexual transmission rate, recovery rates
and modification factors. The source's antibody-dependent enhancement regime `kD, kZ > 1` and
its baseline `nuD > 1 > nuZ` lie in this domain, as do the reference values `kD = nuD = 1`. -/
structure ParamHyps (P : Params) : Prop where
  /-- The human population is positive. -/
  hNh : 0 < P.Nh
  /-- The mosquito population is positive. -/
  hNv : 0 < P.Nv
  /-- The human birth/death rate is positive. -/
  hmu : 0 < P.mu
  /-- The mosquito birth/death rate is positive. -/
  hmuv : 0 < P.muv
  /-- Mosquito-to-human dengue transmission is positive. -/
  hbetaHd : 0 < P.betaHd
  /-- Mosquito-to-human Zika transmission is positive. -/
  hbetaHz : 0 < P.betaHz
  /-- Human-to-mosquito dengue transmission is positive. -/
  hbetaVd : 0 < P.betaVd
  /-- Human-to-mosquito Zika transmission is positive. -/
  hbetaVz : 0 < P.betaVz
  /-- Sexual Zika transmission is nonnegative. -/
  hbetaS : 0 ≤ P.betaS
  /-- The dengue recovery rate is nonnegative. -/
  hgammaD : 0 ≤ P.gammaD
  /-- The Zika recovery rate is nonnegative. -/
  hgammaZ : 0 ≤ P.gammaZ
  /-- The coinfected-mosquito dengue factor is nonnegative. -/
  hnuD : 0 ≤ P.nuD
  /-- The coinfected-mosquito Zika factor is nonnegative. -/
  hnuZ : 0 ≤ P.nuZ
  /-- The dengue enhancement factor is nonnegative. -/
  hkD : 0 ≤ P.kD
  /-- The Zika enhancement factor is nonnegative. -/
  hkZ : 0 ≤ P.kZ

/-- Compartments `0, …, 12` are the nine human classes `S_h, I_d, I_z, I_c, R_d, R_z, J_d, J_z,
R_c` (susceptible; infected with dengue, with Zika, with both; recovered from dengue, from Zika;
infected with dengue and immune to Zika, infected with Zika and immune to dengue; recovered from
both) followed by the four mosquito classes `S_v, I_dv, I_zv, I_cv` (susceptible; infected with
dengue, with Zika, with both). -/
abbrev State := Fin 13 → ℝ

/-- The force of dengue infection on a human, `β_hd (I_dv + ν_d I_cv) / N_h`: coinfected
mosquitoes transmit dengue at the modified rate `ν_d β_hd`. -/
noncomputable def dengueForceHuman (P : Params) (x : State) : ℝ :=
  P.betaHd * (x 10 + P.nuD * x 12) / P.Nh

/-- The force of Zika infection on a human,
`(β_hz (I_zv + ν_z I_cv) + β_s (I_z + I_c + J_z)) / N_h`: mosquitoes infected with Zika or with
both viruses transmit by biting, and humans infected with Zika transmit sexually. -/
noncomputable def zikaForceHuman (P : Params) (x : State) : ℝ :=
  (P.betaHz * (x 11 + P.nuZ * x 12) + P.betaS * (x 2 + x 3 + x 7)) / P.Nh

/-- The force of dengue infection on a mosquito, `β_vd (I_d + I_c + J_d) / N_h`: every
dengue-infected human transmits at the same rate. -/
noncomputable def dengueForceVector (P : Params) (x : State) : ℝ :=
  P.betaVd * (x 1 + x 3 + x 6) / P.Nh

/-- The force of Zika infection on a mosquito, `β_vz (I_z + I_c + J_z) / N_h`: every
Zika-infected human transmits at the same rate. -/
noncomputable def zikaForceVector (P : Params) (x : State) : ℝ :=
  P.betaVz * (x 2 + x 3 + x 7) / P.Nh

/-- The right-hand side of the dengue-Zika coinfection system. Writing `λ_d`, `λ_z` for the
forces of infection on humans and `λ_vd`, `λ_vz` for those on mosquitoes:
`S_h' = μ N_h - (λ_d + λ_z) S_h - μ S_h`,
`I_d' = λ_d S_h - λ_z I_d - (γ_d + μ) I_d`,
`I_z' = λ_z S_h - λ_d I_z - (γ_z + μ) I_z`,
`I_c' = λ_z I_d + λ_d I_z - (γ_d + γ_z + μ) I_c`,
`R_d' = γ_d I_d - k_z λ_z R_d - μ R_d`,
`R_z' = γ_z I_z - k_d λ_d R_z - μ R_z`,
`J_d' = γ_z I_c + k_d λ_d R_z - (γ_d + μ) J_d`,
`J_z' = γ_d I_c + k_z λ_z R_d - (γ_z + μ) J_z`,
`R_c' = γ_d J_d + γ_z J_z - μ R_c`,
`S_v' = μ_v N_v - (λ_vd + λ_vz) S_v - μ_v S_v`,
`I_dv' = λ_vd S_v - λ_vz I_dv - μ_v I_dv`,
`I_zv' = λ_vz S_v - λ_vd I_zv - μ_v I_zv`,
`I_cv' = λ_vz I_dv + λ_vd I_zv - μ_v I_cv`.
Coinfection is sequential in both hosts and vectors, recovery from one virus while coinfected
leaves a human immune to it (`J_d`, `J_z`), and both populations are closed, so the human
components sum to `N_h` and the mosquito components to `N_v` along solutions. -/
noncomputable def field (P : Params) (x : State) : State :=
  ![P.mu * P.Nh - (dengueForceHuman P x + zikaForceHuman P x) * x 0 - P.mu * x 0,
    dengueForceHuman P x * x 0 - zikaForceHuman P x * x 1 - (P.gammaD + P.mu) * x 1,
    zikaForceHuman P x * x 0 - dengueForceHuman P x * x 2 - (P.gammaZ + P.mu) * x 2,
    zikaForceHuman P x * x 1 + dengueForceHuman P x * x 2 - (P.gammaD + P.gammaZ + P.mu) * x 3,
    P.gammaD * x 1 - P.kZ * zikaForceHuman P x * x 4 - P.mu * x 4,
    P.gammaZ * x 2 - P.kD * dengueForceHuman P x * x 5 - P.mu * x 5,
    P.gammaZ * x 3 + P.kD * dengueForceHuman P x * x 5 - (P.gammaD + P.mu) * x 6,
    P.gammaD * x 3 + P.kZ * zikaForceHuman P x * x 4 - (P.gammaZ + P.mu) * x 7,
    P.gammaD * x 6 + P.gammaZ * x 7 - P.mu * x 8,
    P.muv * P.Nv - (dengueForceVector P x + zikaForceVector P x) * x 9 - P.muv * x 9,
    dengueForceVector P x * x 9 - zikaForceVector P x * x 10 - P.muv * x 10,
    zikaForceVector P x * x 9 - dengueForceVector P x * x 11 - P.muv * x 11,
    zikaForceVector P x * x 10 + dengueForceVector P x * x 11 - P.muv * x 12]

/-- The physical state space: every compartment is nonnegative, the nine human compartments sum
to `N_h` and the four mosquito compartments sum to `N_v`. -/
def IsPhysical (P : Params) (x : State) : Prop :=
  (∀ i, 0 ≤ x i) ∧
    x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 = P.Nh ∧
    x 9 + x 10 + x 11 + x 12 = P.Nv

/-- The disease-free state: all humans susceptible, all mosquitoes susceptible. -/
noncomputable def dfe (P : Params) : State :=
  ![P.Nh, 0, 0, 0, 0, 0, 0, 0, 0, P.Nv, 0, 0, 0]

/-- The new-infection matrix `F` of the next-generation construction at the disease-free
equilibrium, in the infected coordinates `(I_d, I_z, I_c, J_d, J_z, I_dv, I_zv, I_cv)`. -/
noncomputable def nextGenF (P : Params) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![0, 0, 0, 0, 0, P.betaHd, 0, P.betaHd * P.nuD;
     0, P.betaS, P.betaS, 0, P.betaS, 0, P.betaHz, P.betaHz * P.nuZ;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     P.betaVd * P.Nv / P.Nh, 0, P.betaVd * P.Nv / P.Nh, P.betaVd * P.Nv / P.Nh, 0, 0, 0, 0;
     0, P.betaVz * P.Nv / P.Nh, P.betaVz * P.Nv / P.Nh, 0, P.betaVz * P.Nv / P.Nh, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0]

/-- The transition matrix `V` of the next-generation construction at the disease-free
equilibrium, in the infected coordinates `(I_d, I_z, I_c, J_d, J_z, I_dv, I_zv, I_cv)`. -/
noncomputable def nextGenV (P : Params) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![P.gammaD + P.mu, 0, 0, 0, 0, 0, 0, 0;
     0, P.gammaZ + P.mu, 0, 0, 0, 0, 0, 0;
     0, 0, P.gammaD + P.gammaZ + P.mu, 0, 0, 0, 0, 0;
     0, 0, -P.gammaZ, P.gammaD + P.mu, 0, 0, 0, 0;
     0, 0, -P.gammaD, 0, P.gammaZ + P.mu, 0, 0, 0;
     0, 0, 0, 0, 0, P.muv, 0, 0;
     0, 0, 0, 0, 0, 0, P.muv, 0;
     0, 0, 0, 0, 0, 0, 0, P.muv]

/-- The basic reproduction number `ρ(F V⁻¹)` of the coinfection model at the disease-free
equilibrium. -/
noncomputable def R0dfe (P : Params) : ℝ := R0 (nextGenF P) (nextGenV P)

/-- `ρ_d = √((N_v / N_h) (β_vd / μ_v) (β_hd / (μ + γ_d)))`, the dengue reproduction number: the
spectral radius of the dengue block of the next-generation matrix, whose square is the
two-generation (human to mosquito to human) dengue number. -/
noncomputable def rhoD (P : Params) : ℝ :=
  Real.sqrt (P.Nv / P.Nh * (P.betaVd / P.muv) * (P.betaHd / (P.mu + P.gammaD)))

/-- `ρ_z = (β_s / (μ + γ_z) + √((β_s / (μ + γ_z))² + 4 (N_v / N_h) (β_vz / μ_v)
(β_hz / (μ + γ_z)))) / 2`, the Zika reproduction number: the spectral radius of the Zika block
of the next-generation matrix, which combines sexual transmission with the vector cycle. -/
noncomputable def rhoZ (P : Params) : ℝ :=
  (P.betaS / (P.mu + P.gammaZ) +
      Real.sqrt ((P.betaS / (P.mu + P.gammaZ)) ^ 2 +
        4 * (P.Nv / P.Nh) * (P.betaVz / P.muv) * (P.betaHz / (P.mu + P.gammaZ)))) / 2

/-- A Zika-only equilibrium: a physical equilibrium with Zika present and every dengue-carrying
class empty. -/
def IsZikaOnlyEquilibrium (P : Params) (x : State) : Prop :=
  IsPhysical P x ∧ field P x = 0 ∧ 0 < x 2 ∧
    x 1 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 6 = 0 ∧ x 7 = 0 ∧ x 8 = 0 ∧ x 10 = 0 ∧ x 12 = 0

/-- A dengue-only equilibrium: a physical equilibrium with dengue present and every
Zika-carrying class empty. -/
def IsDengueOnlyEquilibrium (P : Params) (x : State) : Prop :=
  IsPhysical P x ∧ field P x = 0 ∧ 0 < x 1 ∧
    x 2 = 0 ∧ x 3 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 ∧ x 8 = 0 ∧ x 11 = 0 ∧ x 12 = 0

/-- The new-infection matrix of dengue invading the state `x`, in the dengue-carrying
coordinates `(I_d, I_c, J_d, I_dv, I_cv)`: resident Zika is treated as part of the environment,
so only transmissions of dengue count as new infections. Humans immune to Zika acquire dengue at
the enhanced rate `k_d β_hd`. -/
noncomputable def invasionDengueF (P : Params) (x : State) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, P.betaHd * x 0 / P.Nh, P.betaHd * P.nuD * x 0 / P.Nh;
     0, 0, 0, P.betaHd * x 2 / P.Nh, P.betaHd * P.nuD * x 2 / P.Nh;
     0, 0, 0, P.kD * P.betaHd * x 5 / P.Nh, P.kD * P.betaHd * P.nuD * x 5 / P.Nh;
     P.betaVd * x 9 / P.Nh, P.betaVd * x 9 / P.Nh, P.betaVd * x 9 / P.Nh, 0, 0;
     P.betaVd * x 11 / P.Nh, P.betaVd * x 11 / P.Nh, P.betaVd * x 11 / P.Nh, 0, 0]

/-- The transition matrix of dengue invading the state `x`, in the dengue-carrying coordinates
`(I_d, I_c, J_d, I_dv, I_cv)`: acquiring the resident Zika virus is a transfer, so it leaves
`I_d` for `I_c` and `I_dv` for `I_cv`. -/
noncomputable def invasionDengueV (P : Params) (x : State) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![P.betaHz * x 11 / P.Nh + P.betaS * x 2 / P.Nh + P.gammaD + P.mu, 0, 0, 0, 0;
     -(P.betaHz * x 11 / P.Nh) - P.betaS * x 2 / P.Nh, P.gammaD + P.gammaZ + P.mu, 0, 0, 0;
     0, -P.gammaZ, P.gammaD + P.mu, 0, 0;
     0, 0, 0, P.betaVz * x 2 / P.Nh + P.muv, 0;
     0, 0, 0, -(P.betaVz * x 2 / P.Nh), P.muv]

/-- The dengue invasion reproduction number at the state `x`, the spectral radius of the
next-generation matrix of dengue invading `x`. -/
noncomputable def invasionDengue (P : Params) (x : State) : ℝ :=
  R0 (invasionDengueF P x) (invasionDengueV P x)

/-- `K_vd`, the average relative dengue infectivity of mosquitoes at the state `x`: mosquitoes
already infected with Zika, and susceptible ones that acquire Zika before dying (probability
`β_vz I_z / (β_vz I_z + μ_v N_h)`), transmit dengue with relative factor `ν_d`; the others with
factor `1`. -/
noncomputable def vectorDengueFactor (P : Params) (x : State) : ℝ :=
  x 9 / P.Nv * (P.betaVz * x 2 / (P.betaVz * x 2 + P.muv * P.Nh) * P.nuD +
      P.muv * P.Nh / (P.betaVz * x 2 + P.muv * P.Nh)) +
    x 11 / P.Nv * P.nuD

/-- `K_hd`, the average relative dengue susceptibility of humans at the state `x`: those already
recovered from Zika, and those that recover from Zika before acquiring dengue, acquire dengue
with relative factor `k_d`; the others with factor `1`. A susceptible human acquires Zika before
dengue or death with probability `(β_hz I_zv + β_s I_z) / ((β_hz I_zv + β_s I_z) + (μ + γ_d)
N_h)`, and then recovers from Zika before acquiring dengue or dying with probability
`γ_z / (μ + γ_d + γ_z)`. -/
noncomputable def hostDengueFactor (P : Params) (x : State) : ℝ :=
  x 0 / P.Nh * ((P.betaHz * x 11 + P.betaS * x 2) /
        ((P.betaHz * x 11 + P.betaS * x 2) + (P.mu + P.gammaD) * P.Nh) *
        ((P.mu + P.gammaD + P.kD * P.gammaZ) / (P.mu + P.gammaD + P.gammaZ)) +
      (P.mu + P.gammaD) * P.Nh /
        ((P.betaHz * x 11 + P.betaS * x 2) + (P.mu + P.gammaD) * P.Nh)) +
    x 2 / P.Nh * ((P.mu + P.gammaD + P.kD * P.gammaZ) / (P.mu + P.gammaD + P.gammaZ)) +
    x 5 / P.Nh * P.kD

/-- The new-infection matrix of Zika invading the state `x`, in the Zika-carrying coordinates
`(I_z, I_c, J_z, I_zv, I_cv)`: resident dengue is treated as part of the environment, so only
transmissions of Zika count as new infections. Humans immune to dengue acquire Zika at the
enhanced rates `k_z β_s` and `k_z β_hz`. -/
noncomputable def invasionZikaF (P : Params) (x : State) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![P.betaS * x 0 / P.Nh, P.betaS * x 0 / P.Nh, P.betaS * x 0 / P.Nh,
       P.betaHz * x 0 / P.Nh, P.betaHz * P.nuZ * x 0 / P.Nh;
     P.betaS * x 1 / P.Nh, P.betaS * x 1 / P.Nh, P.betaS * x 1 / P.Nh,
       P.betaHz * x 1 / P.Nh, P.betaHz * P.nuZ * x 1 / P.Nh;
     P.kZ * P.betaS * x 4 / P.Nh, P.kZ * P.betaS * x 4 / P.Nh, P.kZ * P.betaS * x 4 / P.Nh,
       P.kZ * P.betaHz * x 4 / P.Nh, P.kZ * P.betaHz * P.nuZ * x 4 / P.Nh;
     P.betaVz * x 9 / P.Nh, P.betaVz * x 9 / P.Nh, P.betaVz * x 9 / P.Nh, 0, 0;
     P.betaVz * x 10 / P.Nh, P.betaVz * x 10 / P.Nh, P.betaVz * x 10 / P.Nh, 0, 0]

/-- The transition matrix of Zika invading the state `x`, in the Zika-carrying coordinates
`(I_z, I_c, J_z, I_zv, I_cv)`: acquiring the resident dengue virus is a transfer, so it leaves
`I_z` for `I_c` and `I_zv` for `I_cv`. -/
noncomputable def invasionZikaV (P : Params) (x : State) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![P.betaHd * x 10 / P.Nh + P.gammaZ + P.mu, 0, 0, 0, 0;
     -(P.betaHd * x 10 / P.Nh), P.gammaD + P.gammaZ + P.mu, 0, 0, 0;
     0, -P.gammaD, P.gammaZ + P.mu, 0, 0;
     0, 0, 0, P.betaVd * x 1 / P.Nh + P.muv, 0;
     0, 0, 0, -(P.betaVd * x 1 / P.Nh), P.muv]

/-- The Zika invasion reproduction number at the state `x`, the spectral radius of the
next-generation matrix of Zika invading `x`. -/
noncomputable def invasionZika (P : Params) (x : State) : ℝ :=
  R0 (invasionZikaF P x) (invasionZikaV P x)

/-- **Reproduction and invasion numbers for dengue-Zika co-circulation.** In the dengue-Zika
coinfection model `field` with constant human and mosquito populations, the disease-free state
is a physical equilibrium, and the next-generation matrix `F V⁻¹` there is block diagonal by
virus, so the basic reproduction number is `R₀ = max {ρ_d, ρ_z}` with
`ρ_d = √((N_v / N_h) (β_vd / μ_v) (β_hd / (μ + γ_d)))` and `ρ_z` the dominant root of
`ρ² - (β_s / (μ + γ_z)) ρ - N_v β_vz β_hz / (N_h μ_v (μ + γ_z)) = 0`. The square `ρ_d²` is the
two-generation (human to mosquito to human) dengue number `R_d`. The disease-free equilibrium is
locally asymptotically stable when `R₀ < 1`.

Treating the resident virus as part of the environment and applying the next-generation
construction at a boundary equilibrium gives the invasion numbers. At a Zika-only equilibrium,
the dengue invasion number factors as `R̃_d = ρ_d √(K_vd K_hd)`, equivalently
`R̃_d² = R_d K_vd K_hd` in two-generation units, where `K_vd` is the average relative dengue
infectivity of the mosquitoes there (weight `ν_d` for those that are or will become
Zika-infected before death, weight `1` otherwise) and `K_hd` the average relative dengue
susceptibility of the humans there (weight `k_d` for those that have recovered from Zika before
acquiring dengue, weight `1` otherwise); when `k_d = ν_d = 1`, `R̃_d = ρ_d`. A Zika-only
equilibrium is locally asymptotically stable if `ρ_z > 1` and `R̃_d < 1`, and symmetrically a
dengue-only equilibrium is locally asymptotically stable if `ρ_d > 1` and the Zika invasion
number `R̃_z < 1`.

Stability is local asymptotic stability relative to the physical state space, in the sense of
`Domains.Biology.Ecology.ConsumerResourceInvasion.IsLocallyAsymptoticallyStableOn`: from every
physical state near the equilibrium some global forward solution starts, every such solution
converges to the equilibrium, and solutions starting near it stay near it. Nothing is asserted
at the thresholds `R₀ = 1`, `ρ_z = 1` or `R̃_d = 1`, and no instability above them is claimed.
The parameter domain has positive populations, demographic rates and vector transmission rates,
and nonnegative sexual transmission, recovery and modification parameters; the source's
antibody-dependent enhancement regime is `k_d, k_z > 1`. The source states the invasion numbers
as spectral radii and `ρ_d`, `ρ_z` as `R_d`, `R_z`; the page writes the dengue invasion number in
two-generation units, which is the square of the spectral radius and crosses `1` with it.

Source: O. Olawoyin, C. Kribs, "Coinfection, Altered Vector Infectivity, and Antibody-Dependent
Enhancement: The Dengue-Zika Interplay", Bulletin of Mathematical Biology 82(1) (2020) 13,
system (1), Table 3, Lemma 1, Theorem 1 and Sections "Basic Reproductive Number" and "IRNs",
https://doi.org/10.1007/s11538-019-00681-2. Local asymptotic stability from the
next-generation construction follows P. van den Driessche and J. Watmough, "Reproduction numbers
and sub-threshold endemic equilibria for compartmental models of disease transmission",
Mathematical Biosciences 180 (2002) 29-48, Theorem 2. -/
public theorem_wanted basic_and_invasion_reproduction_numbers (P : Params) (hP : ParamHyps P) :
    (IsPhysical P (dfe P) ∧ field P (dfe P) = 0) ∧
    R0dfe P = max (rhoD P) (rhoZ P) ∧
    rhoD P ^ 2 = P.Nv / P.Nh * (P.betaVd / P.muv) * (P.betaHd / (P.mu + P.gammaD)) ∧
    (rhoZ P ^ 2 - P.betaS / (P.mu + P.gammaZ) * rhoZ P -
        P.Nv * P.betaVz * P.betaHz / (P.Nh * P.muv * (P.mu + P.gammaZ)) = 0 ∧
      ∀ r : ℝ, r ^ 2 - P.betaS / (P.mu + P.gammaZ) * r -
        P.Nv * P.betaVz * P.betaHz / (P.Nh * P.muv * (P.mu + P.gammaZ)) = 0 → r ≤ rhoZ P) ∧
    (R0dfe P < 1 →
      IsLocallyAsymptoticallyStableOn (field P) {x | IsPhysical P x} (dfe P)) ∧
    (∀ x, IsZikaOnlyEquilibrium P x →
      invasionDengue P x =
          rhoD P * Real.sqrt (vectorDengueFactor P x * hostDengueFactor P x) ∧
        invasionDengue P x ^ 2 =
          rhoD P ^ 2 * (vectorDengueFactor P x * hostDengueFactor P x) ∧
        (P.kD = 1 → P.nuD = 1 → invasionDengue P x = rhoD P) ∧
        (1 < rhoZ P → invasionDengue P x < 1 →
          IsLocallyAsymptoticallyStableOn (field P) {x | IsPhysical P x} x)) ∧
    (∀ x, IsDengueOnlyEquilibrium P x → 1 < rhoD P → invasionZika P x < 1 →
      IsLocallyAsymptoticallyStableOn (field P) {x | IsPhysical P x} x)

end WantedExt.Biology.Epidemiology.DengueZikaCocirculationWanted
