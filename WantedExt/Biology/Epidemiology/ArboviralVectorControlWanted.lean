/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import MathlibExt.Analysis.ODE.LocalExponentialStability

/-!
# Vector net reproductive number and backward bifurcation in a stage-structured arboviral model

Abboubakar, Kamgang and Tieudjo model an arboviral disease (dengue, chikungunya, yellow fever)
with humans `S_h, V_h, E_h, I_h, R_h` (susceptible, vaccinated with waning immunity, exposed,
infectious, immune), adult female vectors `S_v, E_v, I_v` and the aquatic vector stages egg `E`,
larva `L` and pupa `P`, under individual protection `α₁`, mechanical removal of breeding sites
`α₂`, egg and larva chemical mortality `η₁, η₂` and adulticide mortality `c_m` (system (3)).
A state is `x : Fin 11 → ℝ` in the source's order
`(S_h, V_h, E_h, I_h, R_h, S_v, E_v, I_v, E, L, P)`, at indices `0, …, 10`.

`threshold_dynamics_and_bifurcation` states the source's analysis: the region `D` and its
attraction, the global stability of the trivial equilibrium `𝓔₀` for `𝒩 ≤ 1`
(Theorem 3.2), the instability of `𝓔₀` and the stability of the disease-free equilibrium `𝓔₁`
for `𝒩 > 1` (Theorems 3.1 and 3.4), the endemic equilibria (Theorem 3.5), the
Castillo-Chavez–Song bifurcation at `R₀ = 1` (Theorem 3.6), and the global stability of `𝓔₁`
for the mass-action variant (Theorem 3.11).

## Reading of the source

* The thresholds `𝒩` (7), `R₀` (8), `R_c` (11) and the critical value `β_hv*` (12), the
  equilibria `𝓔₀`, `𝓔₁` (6), the regions `D`, `G`, `D₃` and the mass-action number `R_{0,m}`
  (23) are the source's closed forms. `R₀` is the square root of the radicand of (8), and
  `R_c = ((μ_h + δ)/μ_h) R₀` is (11) by Remark 3.1.
* An endemic equilibrium is an equilibrium with nonnegative components whose infected
  components `E_h, I_h, E_v, I_v` are positive. With no vaccination (`ξ = 0`) every equilibrium
  has `V_h = 0`, so positivity of every component, as Appendix D asks, would leave none.
* Stability is relative to the solutions that start in the region the source names (`D`, `G` or
  `D₃`). `𝓔₀` lies in `G` and in `D₃`, and a state with no vectors at any stage keeps none, so
  the global attraction to `𝓔₁` (Theorems 3.4 and 3.11) is stated for the initial states of `G`
  and of `D₃` with a positive vector population at some stage.
* The source's right null vector has its last component `w₁₁` free and positive. Every right null
  vector of the Jacobian at `(𝓔₁, β_hv*)` has `w₉ = w₁₀ = w₁₁ = 0`: the stage totals
  `(E, L, P, N_v)` solve a disease-free system whose Jacobian at its positive equilibrium is
  nonsingular. The sign choice is therefore `v₈ > 0`, `w₈ > 0`, which fixes the signs of the null
  vectors, as the zero eigenvalue is simple. The theorem is stated with the coefficient `𝒜₁`
  itself; the source's condition (15), `Γ₁ > Γ₂`, is its expansion of `𝒜₁ > 0` through those
  vector formulas and is not restated.
* "There may be zero, one or several endemic equilibria when `R₀ < 1`" (Theorem 3.5, case 4) is
  stated as: each of the three cases occurs for some admissible parameters with `δ > 0`,
  `𝒩 > 1` and `R₀ < 1`.
* `D₃` is the source's region as printed, with `P ≤ l K_L / (k₇ k₈)`. The source's tables give
  `η_h, η_v ∈ [0, 1)` and its figures use `η_h = η_v = ε = 1`, so `ε`, `η_h`, `η_v` range
  over `[0, 1]`.

## References

* H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in transmission
  dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
  <https://doi.org/10.1016/j.mbs.2016.06.002>; preprint arXiv:1509.04919v1, Section 2,
  Theorems 3.1, 3.2, 3.4, 3.5, 3.6, 3.11, Remarks 3.1, 3.2 and Appendices B–D.
* C. Castillo-Chavez and B. Song, *Dynamical models of tuberculosis and their applications*,
  Mathematical Biosciences and Engineering 1 (2004) 361–404, Theorem 4.1.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.Epidemiology.ArboviralVectorControlWanted

open Filter Topology
open scoped Matrix
open MathlibExt.Analysis.ODE (IsForwardSolution)

/-- **Parameters of the arboviral control model** (source Section 2, Tables 2 and 3): human
recruitment `Λh`, natural mortality `μh`, vaccination rate `ξ`, waning rate `ω`, vaccine
efficacy `ε`, biting rate `a`, transmission parameters `βhv` (vector to human) and `βvh`
(human to vector), which the source calls transmission probabilities, human incubation rate
`γh`, disease-induced death rate `δ`, recovery rate `σ`, infectiousness factors `ηh` (exposed
humans) and `ηv` (exposed vectors), vector natural mortality `μv`, vector incubation rate `γv`,
pupa-to-adult rate `θ`, egg-laying rate `μb`, breeding-site capacities `ΓE` (eggs) and `ΓL`
(larvae), aquatic death rates `μE`, `μL`, `μP`, egg-to-larva rate `s`, larva-to-pupa rate `l`,
chemical egg and larva mortalities `η₁`, `η₂`, individual protection `α₁`, mechanical-control
efficacy `α₂` and adulticide mortality `cm`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 2, Tables 2 and 3. -/
structure Params where
  /-- Recruitment rate of humans `Λ_h`. -/
  Λh : ℝ
  /-- Natural mortality rate of humans `μ_h`. -/
  μh : ℝ
  /-- Vaccination rate `ξ`. -/
  ξ : ℝ
  /-- Waning rate of vaccine immunity `ω`. -/
  ω : ℝ
  /-- Vaccine efficacy `ε`. -/
  ε : ℝ
  /-- Biting rate `a`. -/
  a : ℝ
  /-- Transmission parameter from vectors to humans `β_hv` (the source's transmission
  probability). -/
  βhv : ℝ
  /-- Transmission parameter from humans to vectors `β_vh` (the source's transmission
  probability). -/
  βvh : ℝ
  /-- Progression rate of humans from `E_h` to `I_h`, `γ_h`. -/
  γh : ℝ
  /-- Disease-induced death rate of humans `δ`. -/
  δ : ℝ
  /-- Recovery rate of humans `σ`. -/
  σ : ℝ
  /-- Infectiousness factor of exposed humans `η_h`. -/
  ηh : ℝ
  /-- Infectiousness factor of exposed vectors `η_v`. -/
  ηv : ℝ
  /-- Natural mortality rate of adult vectors `μ_v`. -/
  μv : ℝ
  /-- Progression rate of vectors from `E_v` to `I_v`, `γ_v`. -/
  γv : ℝ
  /-- Maturation rate from pupae to adult females `θ`. -/
  θ : ℝ
  /-- Egg-laying rate `μ_b`. -/
  μb : ℝ
  /-- Breeding-site capacity for eggs `Γ_E`. -/
  ΓE : ℝ
  /-- Breeding-site capacity for larvae `Γ_L`. -/
  ΓL : ℝ
  /-- Death rate of eggs `μ_E`. -/
  μE : ℝ
  /-- Death rate of larvae `μ_L`. -/
  μL : ℝ
  /-- Death rate of pupae `μ_P`. -/
  μP : ℝ
  /-- Transfer rate from eggs to larvae `s`. -/
  s : ℝ
  /-- Transfer rate from larvae to pupae `l`. -/
  l : ℝ
  /-- Egg mortality from chemical intervention `η₁`. -/
  η₁ : ℝ
  /-- Larva mortality from chemical intervention `η₂`. -/
  η₂ : ℝ
  /-- Individual protection `α₁`. -/
  α₁ : ℝ
  /-- Efficacy parameter of the mechanical control `α₂`. -/
  α₂ : ℝ
  /-- Adulticide mortality rate `c_m`. -/
  cm : ℝ

/-- **Admissible parameters** (source Section 2 and Tables 2 and 3): positive recruitment,
natural mortalities, biting rate, transmission parameters, incubation and recovery rates,
aquatic transition, death and laying rates and breeding-site capacities; nonnegative
vaccination and waning rates, disease-induced death rate and control mortalities `η₁`, `η₂`,
`cm`; vaccine efficacy and infectiousness factors in `[0, 1]`; `0 ≤ α₁ < 1` and `0 < α₂ ≤ 1`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 2, Tables 2 and 3. -/
structure ParamHyps (p : Params) : Prop where
  Λh_pos : 0 < p.Λh
  μh_pos : 0 < p.μh
  ξ_nonneg : 0 ≤ p.ξ
  ω_nonneg : 0 ≤ p.ω
  ε_nonneg : 0 ≤ p.ε
  ε_le_one : p.ε ≤ 1
  a_pos : 0 < p.a
  βhv_pos : 0 < p.βhv
  βvh_pos : 0 < p.βvh
  γh_pos : 0 < p.γh
  δ_nonneg : 0 ≤ p.δ
  σ_pos : 0 < p.σ
  ηh_nonneg : 0 ≤ p.ηh
  ηh_le_one : p.ηh ≤ 1
  ηv_nonneg : 0 ≤ p.ηv
  ηv_le_one : p.ηv ≤ 1
  μv_pos : 0 < p.μv
  γv_pos : 0 < p.γv
  θ_pos : 0 < p.θ
  μb_pos : 0 < p.μb
  ΓE_pos : 0 < p.ΓE
  ΓL_pos : 0 < p.ΓL
  μE_pos : 0 < p.μE
  μL_pos : 0 < p.μL
  μP_pos : 0 < p.μP
  s_pos : 0 < p.s
  l_pos : 0 < p.l
  η₁_nonneg : 0 ≤ p.η₁
  η₂_nonneg : 0 ≤ p.η₂
  α₁_nonneg : 0 ≤ p.α₁
  α₁_lt_one : p.α₁ < 1
  α₂_pos : 0 < p.α₂
  α₂_le_one : p.α₂ ≤ 1
  cm_nonneg : 0 ≤ p.cm

namespace Params

/-- The parameters with the transmission parameter `β_hv` replaced by `b`.

Source: introduced here, for the bifurcation parameter `β_hv` of H. Abboubakar, J. C. Kamgang and D.
Tieudjo, *Backward bifurcation and control in transmission dynamics of arboviral diseases*,
Mathematical Biosciences 278 (2016) 100–129, arXiv:1509.04919v1, Section 3.2.2. -/
def withβhv (p : Params) (b : ℝ) : Params := { p with βhv := b }

/-- `k₁ = ξ + μ_h` (source (4)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Eq. (4). -/
def k₁ (p : Params) : ℝ := p.ξ + p.μh

/-- `k₂ = ω + μ_h` (source (4)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Eq. (4). -/
def k₂ (p : Params) : ℝ := p.ω + p.μh

/-- `k₃ = μ_h + γ_h` (source (4)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Eq. (4). -/
def k₃ (p : Params) : ℝ := p.μh + p.γh

/-- `k₄ = μ_h + δ + σ` (source (4)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Eq. (4). -/
def k₄ (p : Params) : ℝ := p.μh + p.δ + p.σ

/-- `k₅ = s + μ_E + η₁` (source (4)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Eq. (4). -/
def k₅ (p : Params) : ℝ := p.s + p.μE + p.η₁

/-- `k₆ = l + μ_L + η₂` (source (4)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Eq. (4). -/
def k₆ (p : Params) : ℝ := p.l + p.μL + p.η₂

/-- `k₇ = θ + μ_P` (source (4)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Eq. (4). -/
def k₇ (p : Params) : ℝ := p.θ + p.μP

/-- `k₈ = μ_v + c_m` (source (4)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Eq. (4). -/
def k₈ (p : Params) : ℝ := p.μv + p.cm

/-- `k₉ = μ_v + γ_v + c_m` (source (4)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Eq. (4). -/
def k₉ (p : Params) : ℝ := p.μv + p.γv + p.cm

/-- Egg capacity under mechanical control `K_E = α₂ Γ_E` (source (4)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Eq. (4). -/
def KE (p : Params) : ℝ := p.α₂ * p.ΓE

/-- Larva capacity under mechanical control `K_L = α₂ Γ_L` (source (4)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Eq. (4). -/
def KL (p : Params) : ℝ := p.α₂ * p.ΓL

/-- The vaccine leak `π = 1 - ε` (source (4)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Eq. (4). -/
def leak (p : Params) : ℝ := 1 - p.ε

end Params

/-- A state `(S_h, V_h, E_h, I_h, R_h, S_v, E_v, I_v, E, L, P)` of the model, at indices
`0, …, 10`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 2.1, the state vector `X` of Eq. (5). -/
abbrev State := Fin 11 → ℝ

/-- The human population `N_h = S_h + V_h + E_h + I_h + R_h`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 2. -/
def humanTotal (x : State) : ℝ := x 0 + x 1 + x 2 + x 3 + x 4

/-- The adult female vector population `N_v = S_v + E_v + I_v`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 2.1. -/
def adultVectors (x : State) : ℝ := x 5 + x 6 + x 7

/-- A positive vector population at some stage: `0 < S_v + E_v + I_v + E + L + P`.

Source: introduced here, for the statement of the threshold and bifurcation results of H.
Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in transmission dynamics
of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129, arXiv:1509.04919v1. -/
def HasVectors (x : State) : Prop := 0 < adultVectors x + x 8 + x 9 + x 10

/-- **The vector field for given forces of infection** `λ_h` (`fh`) and `λ_v` (`fv`), the
right-hand side of the source's system (3):
`S_h' = Λ_h + ω V_h - (λ_h + ξ + μ_h) S_h`, `V_h' = ξ S_h - ((1 - ε) λ_h + ω + μ_h) V_h`,
`E_h' = λ_h (S_h + (1 - ε) V_h) - (μ_h + γ_h) E_h`, `I_h' = γ_h E_h - (μ_h + δ + σ) I_h`,
`R_h' = σ I_h - μ_h R_h`, `S_v' = θ P - λ_v S_v - (μ_v + c_m) S_v`,
`E_v' = λ_v S_v - (μ_v + γ_v + c_m) E_v`, `I_v' = γ_v E_v - (μ_v + c_m) I_v`,
`E' = μ_b (1 - E/(α₂ Γ_E)) N_v - (s + μ_E + η₁) E`,
`L' = s E (1 - L/(α₂ Γ_L)) - (l + μ_L + η₂) L` and `P' = l L - (θ + μ_P) P`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Eqs. (2) and (3). -/
def fieldWith (p : Params) (fh fv : ℝ) (x : State) : State :=
  ![p.Λh + p.ω * x 1 - (fh + p.ξ + p.μh) * x 0,
    p.ξ * x 0 - ((1 - p.ε) * fh + p.ω + p.μh) * x 1,
    fh * (x 0 + (1 - p.ε) * x 1) - (p.μh + p.γh) * x 2,
    p.γh * x 2 - (p.μh + p.δ + p.σ) * x 3,
    p.σ * x 3 - p.μh * x 4,
    p.θ * x 10 - fv * x 5 - (p.μv + p.cm) * x 5,
    fv * x 5 - (p.μv + p.γv + p.cm) * x 6,
    p.γv * x 6 - (p.μv + p.cm) * x 7,
    p.μb * (1 - x 8 / (p.α₂ * p.ΓE)) * adultVectors x - (p.s + p.μE + p.η₁) * x 8,
    p.s * x 8 * (1 - x 9 / (p.α₂ * p.ΓL)) - (p.l + p.μL + p.η₂) * x 9,
    p.l * x 9 - (p.θ + p.μP) * x 10]

/-- Force of infection on humans with standard incidence (source (2)):
`λ_h^c = (1 - α₁) a β_hv (η_v E_v + I_v) / N_h`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 2 and Eq. (2). -/
def forceOnHumans (p : Params) (x : State) : ℝ :=
  (1 - p.α₁) * (p.a * p.βhv * (p.ηv * x 6 + x 7) / humanTotal x)

/-- Force of infection on vectors with standard incidence (source (2)):
`λ_v^c = (1 - α₁) a β_vh (η_h E_h + I_h) / N_h`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 2 and Eq. (2). -/
def forceOnVectors (p : Params) (x : State) : ℝ :=
  (1 - p.α₁) * (p.a * p.βvh * (p.ηh * x 2 + x 3) / humanTotal x)

/-- **The model with standard incidence**, the source's system (3).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Eqs. (2) and (3). -/
def field (p : Params) (x : State) : State :=
  fieldWith p (forceOnHumans p x) (forceOnVectors p x) x

/-- **The model with mass-action incidence** (source Section 3.3.2, (22)): system (3) with
`λ_h^m = a (1 - α₁) β_hv (η_v E_v + I_v)` and `λ_v^m = a (1 - α₁) β_vh (η_h E_h + I_h)`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 3.3.2, Eq. (22). -/
def massField (p : Params) (x : State) : State :=
  fieldWith p (p.a * (1 - p.α₁) * p.βhv * (p.ηv * x 6 + x 7))
    (p.a * (1 - p.α₁) * p.βvh * (p.ηh * x 2 + x 3)) x

/-- **Net reproductive number of the vector population** (source (7)):
`𝒩 = μ_b θ l s / (k₅ k₆ k₇ k₈)`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Eq. (7). -/
def netReproductiveNumber (p : Params) : ℝ :=
  p.μb * p.θ * p.l * p.s / (p.k₅ * p.k₆ * p.k₇ * p.k₈)

/-- Susceptible humans at the disease-free equilibria, `S_h⁰ = Λ_h k₂ / (μ_h (k₂ + ξ))`
(source (6)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 3.1, Eq. (6). -/
def humanS₀ (p : Params) : ℝ := p.Λh * p.k₂ / (p.μh * (p.k₂ + p.ξ))

/-- Vaccinated humans at the disease-free equilibria, `V_h⁰ = ξ Λ_h / (μ_h (k₂ + ξ))`
(source (6)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 3.1, Eq. (6). -/
def humanV₀ (p : Params) : ℝ := p.ξ * p.Λh / (p.μh * (p.k₂ + p.ξ))

/-- Adult vectors at `𝓔₁`, `N_v⁰ = K_E K_L k₅ k₆ (𝒩 - 1) / (μ_b (K_E s + k₆ K_L))`
(source (6)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 3.1, Eq. (6). -/
def vectors₀ (p : Params) : ℝ :=
  p.KE * p.KL * p.k₅ * p.k₆ * (netReproductiveNumber p - 1) /
    (p.μb * (p.KE * p.s + p.k₆ * p.KL))

/-- Eggs at `𝓔₁`, `E = K_E K_L k₅ k₆ k₇ k₈ (𝒩 - 1) / (s (μ_b l K_L θ + k₅ k₇ k₈ K_E))`
(source (6)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 3.1, Eq. (6). -/
def eggs₀ (p : Params) : ℝ :=
  p.KE * p.KL * p.k₅ * p.k₆ * p.k₇ * p.k₈ * (netReproductiveNumber p - 1) /
    (p.s * (p.μb * p.l * p.KL * p.θ + p.k₅ * p.k₇ * p.k₈ * p.KE))

/-- Larvae at `𝓔₁`, `L = K_E K_L k₅ k₆ k₇ k₈ (𝒩 - 1) / (μ_b θ l (K_E s + k₆ K_L))`
(source (6)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 3.1, Eq. (6). -/
def larvae₀ (p : Params) : ℝ :=
  p.KE * p.KL * p.k₅ * p.k₆ * p.k₇ * p.k₈ * (netReproductiveNumber p - 1) /
    (p.μb * p.θ * p.l * (p.KE * p.s + p.k₆ * p.KL))

/-- Pupae at `𝓔₁`, `P = K_E K_L k₅ k₆ k₈ (𝒩 - 1) / (μ_b θ (K_E s + k₆ K_L))` (source (6)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 3.1, Eq. (6). -/
def pupae₀ (p : Params) : ℝ :=
  p.KE * p.KL * p.k₅ * p.k₆ * p.k₈ * (netReproductiveNumber p - 1) /
    (p.μb * p.θ * (p.KE * p.s + p.k₆ * p.KL))

/-- **The trivial equilibrium** `𝓔₀ = (S_h⁰, V_h⁰, 0, …, 0)`, without vectors and disease
(source Section 3.1).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 3.1, Eq. (6). -/
def trivialEquilibrium (p : Params) : State :=
  ![humanS₀ p, humanV₀ p, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- **The disease-free equilibrium with vectors**
`𝓔₁ = (S_h⁰, V_h⁰, 0, 0, 0, N_v⁰, 0, 0, E, L, P)` (source (6)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 3.1, Eq. (6). -/
def diseaseFreeEquilibrium (p : Params) : State :=
  ![humanS₀ p, humanV₀ p, 0, 0, 0, vectors₀ p, 0, 0, eggs₀ p, larvae₀ p, pupae₀ p]

/-- The square `R₀²` of the basic reproduction number, the radicand of the source's (8):
`a² (1 - α₁)² β_hv β_vh μ_h k₅ k₆ (γ_h + k₄ η_h) (γ_v + k₈ η_v) (k₂ + π ξ) K_E K_L (𝒩 - 1)`
divided by `k₃ k₄ k₈ k₉ μ_b Λ_h (k₂ + ξ) (k₆ K_L + s K_E)`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Theorem 3.1, Eq. (8). -/
def r0Sq (p : Params) : ℝ :=
  p.a ^ 2 * (1 - p.α₁) ^ 2 * p.βhv * p.βvh * p.μh * p.k₅ * p.k₆ * (p.γh + p.k₄ * p.ηh) *
      (p.γv + p.k₈ * p.ηv) * (p.k₂ + p.leak * p.ξ) * p.KE * p.KL *
      (netReproductiveNumber p - 1) /
    (p.k₃ * p.k₄ * p.k₈ * p.k₉ * p.μb * p.Λh * (p.k₂ + p.ξ) * (p.k₆ * p.KL + p.s * p.KE))

/-- **The basic reproduction number** `R₀ = √(r0Sq p)` (source (8)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Theorem 3.1, Eq. (8). -/
def r0 (p : Params) : ℝ := Real.sqrt (r0Sq p)

/-- **The threshold `R_c`** of the source's (11): `R_c = ((μ_h + δ)/μ_h) R₀`, so that
`R_c² = ((μ_h + δ)/μ_h)² R₀²` (Remark 3.1).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Eq. (11) and Remark 3.1. -/
def rc (p : Params) : ℝ := (p.μh + p.δ) / p.μh * r0 p

/-- **The threshold `R₁ = R₀² |_{δ = 0}`** (source Section 3.2.1).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 3.2.1. -/
def r1 (p : Params) : ℝ := r0Sq { p with δ := 0 }

/-- **The critical transmission parameter** `β_hv*` of the source's (12), at which `R₀ = 1`
when `𝒩 > 1`:
`k₃ k₄ k₈ k₉ μ_b Λ_h (ξ + k₂) (k₆ K_L + s K_E)` divided by
`a² (1 - α₁)² β_vh μ_h k₅ k₆ (γ_h + k₄ η_h) (γ_v + k₈ η_v) (π ξ + k₂) K_E K_L (𝒩 - 1)`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 3.2.2, Eq. (12). -/
def betaStar (p : Params) : ℝ :=
  p.k₃ * p.k₄ * p.k₈ * p.k₉ * p.μb * p.Λh * (p.ξ + p.k₂) * (p.k₆ * p.KL + p.s * p.KE) /
    (p.a ^ 2 * (1 - p.α₁) ^ 2 * p.βvh * p.μh * p.k₅ * p.k₆ * (p.γh + p.k₄ * p.ηh) *
      (p.γv + p.k₈ * p.ηv) * (p.leak * p.ξ + p.k₂) * p.KE * p.KL *
      (netReproductiveNumber p - 1))

/-- **The reproduction number of the mass-action model** (source (23)):
`R_{0,m} = √(R^m_hv R^m_vh)` with
`R^m_hv = a (1 - α₁) β_hv Λ_h (γ_h + k₄ η_h) (π ξ + k₂) / (μ_h k₃ k₄ (ξ + k₂))` and
`R^m_vh = a (1 - α₁) β_vh (γ_v + k₈ η_v) θ P / (k₈² k₉)`, with `P` the pupae of `𝓔₁`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 3.3.2, Eq. (23). -/
def r0Mass (p : Params) : ℝ :=
  Real.sqrt
    (p.a * (1 - p.α₁) * p.βhv * p.Λh * (p.γh + p.k₄ * p.ηh) * (p.leak * p.ξ + p.k₂) /
        (p.μh * p.k₃ * p.k₄ * (p.ξ + p.k₂)) *
      (p.a * (1 - p.α₁) * p.βvh * (p.γv + p.k₈ * p.ηv) * p.θ * pupae₀ p /
        (p.k₈ ^ 2 * p.k₉)))

/-- **The region `D`** (source Section 2.1): states with nonnegative components, `N_h ≤ Λ_h/μ_h`,
`E ≤ K_E`, `L ≤ K_L`, `P ≤ l K_L / k₇` and `N_v ≤ θ l K_L / (k₇ k₈)`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 2.1. -/
def regionD (p : Params) : Set State :=
  {x | (∀ i, 0 ≤ x i) ∧ humanTotal x ≤ p.Λh / p.μh ∧ x 8 ≤ p.KE ∧ x 9 ≤ p.KL ∧
    x 10 ≤ p.l * p.KL / p.k₇ ∧ adultVectors x ≤ p.θ * p.l * p.KL / (p.k₇ * p.k₈)}

/-- **The region `G`** (source Section 3.1.3): the states of `D` with
`Λ_h/(μ_h + δ) ≤ N_h`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 3.1.3. -/
def regionG (p : Params) : Set State :=
  {x | x ∈ regionD p ∧ p.Λh / (p.μh + p.δ) ≤ humanTotal x}

/-- **The region `D₃`** as the source defines it (Section 3.3.2): the states of `D` with
`S_v ≤ N_v⁰` and `P ≤ l K_L / (k₇ k₈)`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 3.3.2. -/
def regionD₃ (p : Params) : Set State :=
  {x | x ∈ regionD p ∧ x 5 ≤ vectors₀ p ∧ x 10 ≤ p.l * p.KL / (p.k₇ * p.k₈)}

/-- **Lyapunov stability relative to `S`.** For every `ε > 0` there is `r > 0` such that every
forward solution of `x' = f x` that starts in `S` within `r` of `e` stays within `ε` of `e` at
all times `t ≥ 0`.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.1, Definition 4.1 (p.
112), relative to a set of initial states, introduced here. -/
def IsLyapunovStableOn (f : State → State) (S : Set State) (e : State) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ x : ℝ → State, IsForwardSolution f x → x 0 ∈ S → ‖x 0 - e‖ < r →
    ∀ t, 0 ≤ t → ‖x t - e‖ < ε

/-- **Local asymptotic stability relative to `S`.** `e` is Lyapunov stable relative to `S`, and
there is `r > 0` such that every forward solution of `x' = f x` that starts in `S` within `r`
of `e` tends to `e`.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.1, Definition 4.1 (p.
112), relative to a set of initial states, introduced here. -/
def IsLocallyAsymptoticallyStableOn (f : State → State) (S : Set State) (e : State) : Prop :=
  IsLyapunovStableOn f S e ∧
    ∃ r > 0, ∀ x : ℝ → State, IsForwardSolution f x → x 0 ∈ S → ‖x 0 - e‖ < r →
      Tendsto x atTop (𝓝 e)

/-- **Global asymptotic stability relative to `S`.** `e` is Lyapunov stable relative to `S`, and
every forward solution of `x' = f x` that starts in `S` tends to `e`.

Source: introduced here, for the global stability on a region in Theorems 3.2, 3.4 and 3.11 of H.
Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in transmission dynamics
of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129, arXiv:1509.04919v1. -/
def IsGloballyAsymptoticallyStableOn (f : State → State) (S : Set State) (e : State) : Prop :=
  IsLyapunovStableOn f S e ∧
    ∀ x : ℝ → State, IsForwardSolution f x → x 0 ∈ S → Tendsto x atTop (𝓝 e)

/-- **Endemic equilibrium** of the model with standard incidence: an equilibrium with
nonnegative components and positive `E_h`, `I_h`, `E_v`, `I_v`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Appendix D; the positivity convention, positive in the infected components only,
is introduced here. -/
def IsEndemicEquilibrium (p : Params) (x : State) : Prop :=
  field p x = 0 ∧ (∀ i, 0 ≤ x i) ∧ 0 < x 2 ∧ 0 < x 3 ∧ 0 < x 6 ∧ 0 < x 7

/-- **Jacobian** of the model at `x`, with entries `∂f_k/∂x_i`.

Source: introduced here; at `(𝓔₁, β_hv*)` it is the matrix of Eq. (13) of H. Abboubakar, J. C.
Kamgang and D. Tieudjo, *Backward bifurcation and control in transmission dynamics of arboviral
diseases*, Mathematical Biosciences 278 (2016) 100–129, arXiv:1509.04919v1. -/
def jacobian (p : Params) (x : State) : Matrix (Fin 11) (Fin 11) ℝ :=
  Matrix.of fun k i => deriv (fun t : ℝ => field p (Function.update x i t) k) (x i)

/-- Second partial derivative `∂²f_k/∂x_i∂x_j` of the model at `x`.

Source: introduced here, for the coefficient `𝒜₁` of Eq. (14) of H. Abboubakar, J. C. Kamgang and D.
Tieudjo, *Backward bifurcation and control in transmission dynamics of arboviral diseases*,
Mathematical Biosciences 278 (2016) 100–129, arXiv:1509.04919v1. -/
def secondPartial (p : Params) (k i j : Fin 11) (x : State) : ℝ :=
  deriv (fun u : ℝ => deriv (fun t : ℝ => field p (Function.update (Function.update x i u) j t) k)
    (Function.update x i u j)) (x i)

/-- Mixed second partial derivative `∂²f_k/∂x_i∂β_hv` of the model at `x`.

Source: introduced here, for the coefficient `𝒜₂` of Eq. (14) of H. Abboubakar, J. C. Kamgang and D.
Tieudjo, *Backward bifurcation and control in transmission dynamics of arboviral diseases*,
Mathematical Biosciences 278 (2016) 100–129, arXiv:1509.04919v1. -/
def betaPartial (p : Params) (k i : Fin 11) (x : State) : ℝ :=
  deriv (fun u : ℝ => deriv (fun b : ℝ => field (p.withβhv b) (Function.update x i u) k) p.βhv)
    (x i)

/-- The parameters at the critical value, `β_hv = β_hv*`.

Source: introduced here, for the critical value of Eq. (12) of H. Abboubakar, J. C. Kamgang and D.
Tieudjo, *Backward bifurcation and control in transmission dynamics of arboviral diseases*,
Mathematical Biosciences 278 (2016) 100–129, arXiv:1509.04919v1. -/
def criticalParams (p : Params) : Params := p.withβhv (betaStar p)

/-- The Jacobian of the model at `(𝓔₁, β_hv*)` (source (13)).

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 3.2.2, Eq. (13). -/
def criticalJacobian (p : Params) : Matrix (Fin 11) (Fin 11) ℝ :=
  jacobian (criticalParams p) (diseaseFreeEquilibrium p)

/-- **The bifurcation coefficient `𝒜₁`** (source (14)):
`∑_{k,i,j} v_k w_i w_j ∂²f_k/∂x_i∂x_j` at `(𝓔₁, β_hv*)`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 3.2.2, Eq. (14); C. Castillo-Chavez and B. Song, *Dynamical models of
tuberculosis and their applications*, Mathematical Biosciences and Engineering 1 (2004) 361–404,
Theorem 4.1. -/
def bifurcationA₁ (p : Params) (v w : State) : ℝ :=
  ∑ k, ∑ i, ∑ j, v k * w i * w j *
    secondPartial (criticalParams p) k i j (diseaseFreeEquilibrium p)

/-- **The bifurcation coefficient `𝒜₂`** (source (14)):
`∑_{k,i} v_k w_i ∂²f_k/∂x_i∂β_hv` at `(𝓔₁, β_hv*)`.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 3.2.2, Eq. (14); C. Castillo-Chavez and B. Song, *Dynamical models of
tuberculosis and their applications*, Mathematical Biosciences and Engineering 1 (2004) 361–404,
Theorem 4.1. -/
def bifurcationA₂ (p : Params) (v w : State) : ℝ :=
  ∑ k, ∑ i, v k * w i * betaPartial (criticalParams p) k i (diseaseFreeEquilibrium p)

/-- **Backward bifurcation at `β_hv = β_hv*`** (Castillo-Chavez–Song Theorem 4.1(i)), with
stability relative to `D`: for `β_hv < β_hv*` close to `β_hv*`, `𝓔₁` is locally asymptotically
stable and an endemic equilibrium `e(β_hv)`, tending to `𝓔₁` as `β_hv → β_hv*`, is not
Lyapunov stable; for `β_hv > β_hv*` close to `β_hv*`, `𝓔₁` is not Lyapunov stable, and some
neighbourhood of `𝓔₁` holds no endemic equilibrium.

Source: C. Castillo-Chavez and B. Song, *Dynamical models of tuberculosis and their applications*,
Mathematical Biosciences and Engineering 1 (2004) 361–404, Theorem 4.1(i); stability relative to `D`
is introduced here. -/
def IsBackwardBifurcation (p : Params) : Prop :=
  (∀ᶠ b in 𝓝[<] betaStar p, IsLocallyAsymptoticallyStableOn (field (p.withβhv b)) (regionD p)
    (diseaseFreeEquilibrium p)) ∧
  (∀ᶠ b in 𝓝[>] betaStar p,
    ¬ IsLyapunovStableOn (field (p.withβhv b)) (regionD p) (diseaseFreeEquilibrium p)) ∧
  (∃ e : ℝ → State, Tendsto e (𝓝[<] betaStar p) (𝓝 (diseaseFreeEquilibrium p)) ∧
    ∀ᶠ b in 𝓝[<] betaStar p, IsEndemicEquilibrium (p.withβhv b) (e b) ∧
      ¬ IsLyapunovStableOn (field (p.withβhv b)) (regionD p) (e b)) ∧
  ∃ U ∈ 𝓝 (diseaseFreeEquilibrium p), ∀ᶠ b in 𝓝[>] betaStar p,
    ∀ x ∈ U, ¬ IsEndemicEquilibrium (p.withβhv b) x

/-- **Forward bifurcation at `β_hv = β_hv*`** (Castillo-Chavez–Song Theorem 4.1(iv)), with
stability relative to `D`: for `β_hv < β_hv*` close to `β_hv*`, `𝓔₁` is locally asymptotically
stable and some neighbourhood of `𝓔₁` holds no endemic equilibrium; for `β_hv > β_hv*` close
to `β_hv*`, `𝓔₁` is not Lyapunov stable and an endemic equilibrium `e(β_hv)`, tending to `𝓔₁`
as `β_hv → β_hv*`, is locally asymptotically stable.

Source: C. Castillo-Chavez and B. Song, *Dynamical models of tuberculosis and their applications*,
Mathematical Biosciences and Engineering 1 (2004) 361–404, Theorem 4.1(iv); stability relative to
`D` is introduced here. -/
def IsForwardBifurcation (p : Params) : Prop :=
  (∀ᶠ b in 𝓝[<] betaStar p, IsLocallyAsymptoticallyStableOn (field (p.withβhv b)) (regionD p)
    (diseaseFreeEquilibrium p)) ∧
  (∀ᶠ b in 𝓝[>] betaStar p,
    ¬ IsLyapunovStableOn (field (p.withβhv b)) (regionD p) (diseaseFreeEquilibrium p)) ∧
  (∃ e : ℝ → State, Tendsto e (𝓝[>] betaStar p) (𝓝 (diseaseFreeEquilibrium p)) ∧
    ∀ᶠ b in 𝓝[>] betaStar p, IsEndemicEquilibrium (p.withβhv b) (e b) ∧
      IsLocallyAsymptoticallyStableOn (field (p.withβhv b)) (regionD p) (e b)) ∧
  ∃ U ∈ 𝓝 (diseaseFreeEquilibrium p), ∀ᶠ b in 𝓝[<] betaStar p,
    ∀ x ∈ U, ¬ IsEndemicEquilibrium (p.withβhv b) x

/-- **Vector net reproductive number and backward bifurcation in a stage-structured arboviral
model** (Abboubakar, Kamgang and Tieudjo). For admissible parameters `p`, with `field p` the
model (3) with standard incidence:

1. `D` is positively invariant: every forward solution that starts in `D` stays in `D`. Every
   forward solution with nonnegative initial state approaches `D`: its distance to `D` tends
   to `0`. If `𝒩 ≤ 1`, the trivial equilibrium `𝓔₀` is globally asymptotically stable relative
   to `D` (Theorem 3.2).
2. If `𝒩 > 1`: `𝓔₀` is not Lyapunov stable relative to `D`; if `R₀ < 1`, the disease-free
   equilibrium `𝓔₁` is locally asymptotically stable relative to `D` (Theorem 3.1); if
   `R₀ < R_c < 1`, `𝓔₁` is Lyapunov stable relative to the states of `G` with a positive vector
   population at some stage and attracts every forward solution starting at such a state
   (Theorem 3.4).
3. If `𝒩 > 1`: with `δ = 0`, there is exactly one endemic equilibrium when `R₁ > 1` and none
   when `R₁ ≤ 1`; with `δ > 0` and `R₀ > 1`, there is an endemic equilibrium (Theorem 3.5).
4. If `𝒩 > 1`, take `β_hv` as bifurcation parameter: `R₀ = 1` at `β_hv*`; the Jacobian at
   `(𝓔₁, β_hv*)` has `0` as a simple root of its characteristic polynomial, and each of its
   other complex eigenvalues has negative real part; for a right null vector `w` and a left null
   vector `v` of that Jacobian with `w₈ > 0` and `v₈ > 0` (index `7`, the component `I_v`),
   `𝒜₂ > 0`, the model undergoes a backward bifurcation at `β_hv*` if `𝒜₁ > 0` and a forward
   bifurcation if `𝒜₁ < 0` (Theorem 3.6).
5. If `𝒩 > 1` and `R_{0,m} < 1`, `𝓔₁` is Lyapunov stable for the mass-action model relative to
   the states of `D₃` with a positive vector population at some stage, and attracts every
   forward solution of that model starting at such a state (Theorem 3.11).
6. If `δ = 0`, then `R_c = R₀` (Remark 3.2).

Moreover, each of the following occurs for some admissible parameters with `δ > 0`, `𝒩 > 1` and
`R₀ < 1` (Theorem 3.5, case 4): no endemic equilibrium, exactly one endemic equilibrium, and two
distinct endemic equilibria.

Source: H. Abboubakar, J. C. Kamgang and D. Tieudjo, *Backward bifurcation and control in
transmission dynamics of arboviral diseases*, Mathematical Biosciences 278 (2016) 100–129,
arXiv:1509.04919v1, Section 2.1, Theorems 3.1, 3.2, 3.4, 3.5, 3.6 and 3.11, Remarks 3.1 and 3.2;
C. Castillo-Chavez and B. Song, Mathematical Biosciences and Engineering 1 (2004) 361–404,
Theorem 4.1. The source states Theorems 3.4 and 3.11 on all of `G` and `D₃`, which hold `𝓔₀`;
the attraction to `𝓔₁` is restricted here to their states with vectors. The source does not prove
that the zero eigenvalue at `(𝓔₁, β_hv*)` is simple with every other eigenvalue in the open left
half-plane, which it asserts, nor that the three cases of Theorem 3.5, case 4 occur: it shows two
endemic equilibria for `R₀ < 1` numerically (Figure 2). -/
theorem_wanted threshold_dynamics_and_bifurcation :
    (∀ p : Params, ParamHyps p →
      (∀ x : ℝ → State, IsForwardSolution (field p) x → x 0 ∈ regionD p →
        ∀ t, 0 ≤ t → x t ∈ regionD p) ∧
      (∀ x : ℝ → State, IsForwardSolution (field p) x → (∀ i, 0 ≤ x 0 i) →
        Tendsto (fun t => Metric.infDist (x t) (regionD p)) atTop (𝓝 0)) ∧
      (netReproductiveNumber p ≤ 1 →
        IsGloballyAsymptoticallyStableOn (field p) (regionD p) (trivialEquilibrium p)) ∧
      (1 < netReproductiveNumber p →
        ¬ IsLyapunovStableOn (field p) (regionD p) (trivialEquilibrium p) ∧
        (r0 p < 1 → IsLocallyAsymptoticallyStableOn (field p) (regionD p)
          (diseaseFreeEquilibrium p)) ∧
        (r0 p < rc p → rc p < 1 → IsGloballyAsymptoticallyStableOn (field p)
          {x | x ∈ regionG p ∧ HasVectors x} (diseaseFreeEquilibrium p)) ∧
        (p.δ = 0 → (1 < r1 p → ∃! x, IsEndemicEquilibrium p x) ∧
          (r1 p ≤ 1 → ¬ ∃ x, IsEndemicEquilibrium p x)) ∧
        (0 < p.δ → 1 < r0 p → ∃ x, IsEndemicEquilibrium p x) ∧
        r0 (criticalParams p) = 1 ∧
        (∃ q : Polynomial ℝ, (criticalJacobian p).charpoly = Polynomial.X * q ∧
          q.eval 0 ≠ 0) ∧
        (∀ z ∈ spectrum ℂ ((criticalJacobian p).map (algebraMap ℝ ℂ)), z = 0 ∨ z.re < 0) ∧
        (∀ v w : State, criticalJacobian p *ᵥ w = 0 → v ᵥ* criticalJacobian p = 0 →
          0 < v 7 → 0 < w 7 →
          0 < bifurcationA₂ p v w ∧ (0 < bifurcationA₁ p v w → IsBackwardBifurcation p) ∧
            (bifurcationA₁ p v w < 0 → IsForwardBifurcation p)) ∧
        (r0Mass p < 1 → IsGloballyAsymptoticallyStableOn (massField p)
          {x | x ∈ regionD₃ p ∧ HasVectors x} (diseaseFreeEquilibrium p))) ∧
      (p.δ = 0 → rc p = r0 p)) ∧
    (∃ p : Params, ParamHyps p ∧ 0 < p.δ ∧ 1 < netReproductiveNumber p ∧ r0 p < 1 ∧
      ¬ ∃ x, IsEndemicEquilibrium p x) ∧
    (∃ p : Params, ParamHyps p ∧ 0 < p.δ ∧ 1 < netReproductiveNumber p ∧ r0 p < 1 ∧
      ∃! x, IsEndemicEquilibrium p x) ∧
    (∃ p : Params, ParamHyps p ∧ 0 < p.δ ∧ 1 < netReproductiveNumber p ∧ r0 p < 1 ∧
      ∃ x y, IsEndemicEquilibrium p x ∧ IsEndemicEquilibrium p y ∧ x ≠ y)

end WantedExt.Biology.Epidemiology.ArboviralVectorControlWanted
