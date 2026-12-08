/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace WantedExt.Biology.DemographicRedundancyWanted

/-- Compartment abundances or fractions indexed by `Fin n`. -/
abbrev State (n : ℕ) := Fin n → ℝ

/-- Total abundance. -/
noncomputable def population {n : ℕ} (Y : State n) : ℝ := ∑ i, Y i

/-- Nonnegative abundances with strictly positive total population. -/
def PopulationState {n : ℕ} (Y : State n) : Prop :=
  (∀ i, 0 ≤ Y i) ∧ 0 < population Y

/-- Population fractions; normalization is used only at positive total population. -/
noncomputable def fractions {n : ℕ} (Y : State n) : State n :=
  fun i => Y i / population Y

/-- Nill's tensor (Section 2, Lemma 1):
`Q^i_{jk}(ν) = (δ_ij * (ν k - ν j) + δ_ik * (ν j - ν k)) / 2` with Kronecker deltas `δ_ij`; it is
symmetric in `j, k`. -/
noncomputable def correctionTensor {n : ℕ} (ν : State n) (i j k : Fin n) : ℝ :=
  ((if i = j then ν k - ν j else 0) + (if i = k then ν j - ν k else 0)) / 2

/-- `Q_i(Y) = ∑ j, ∑ k, Q^i_{jk}(ν) * Y j * Y k`, which equals
`Y i * (∑ k, ν k * Y k - ν i * ∑ k, Y k)` (Nill, Lemma 1). -/
noncomputable def correction {n : ℕ} (ν Y : State n) : State n :=
  fun i => ∑ j, ∑ k, correctionTensor ν i j k * Y j * Y k

/-- `F i = V(Y) i - ν i * Y i - Q_i(Y) / N(Y)` with `N(Y) = ∑ k, Y k`; when
`∑ i, V(Y) i = ∑ i, ν i * Y i`, this is `V - (N'/N) • Y`, the projection of `V` onto the leaves of
constant population (Nill, Section 2, eq. (2)). -/
noncomputable def projectedField {n : ℕ} (ν : State n) (V : State n → State n)
    (Y : State n) : State n :=
  fun i => V Y i - ν i * Y i - correction ν Y i / population Y

/-- Velocity of population fractions computed by differentiating `Y_i / N`. -/
noncomputable def normalizedVelocity {n : ℕ} (V : State n → State n)
    (Y : State n) : State n :=
  fun i => (V Y i - Y i * population (V Y) / population Y) / population Y

/-- For all `n`, `ν : ℝⁿ` and `V : ℝⁿ → ℝⁿ` with `∑ i, V(Y) i = ∑ i, ν i * Y i` at every `Y ≥ 0`
with `N(Y) = ∑ i, Y i > 0`: at each such `Y`, `(∑ j, ν j * Y j) / N * Y i = ν i * Y i + Q_i(Y) / N`,
the projected field `F` has `∑ i, F i = 0`, and the fraction velocity equals `F(Y) / N`; along any
curve with `Y' = V(Y)` at a time where `Y ≥ 0` and `N > 0`, `(Y i / N)' = F_i(Y) / N`; and if
`V(c • Y) = c • V(Y)` for all `c > 0` on that cone, then `F(c • Y) = c • F(Y)`, the fraction
velocity equals `F(Y / N)`, and `(Y i / N)' = F_i(Y / N)`. -/
def ProjectionLaw : Prop :=
  ∀ (n : ℕ) (ν : State n) (V : State n → State n),
    (∀ Y, PopulationState Y → population (V Y) = ∑ i, ν i * Y i) →
    (∀ Y, PopulationState Y →
      (∀ i, (∑ j, ν j * Y j) / population Y * Y i =
        ν i * Y i + correction ν Y i / population Y) ∧
      population (projectedField ν V Y) = 0 ∧
      normalizedVelocity V Y = fun i => projectedField ν V Y i / population Y) ∧
    (∀ (Y : ℝ → State n) (t : ℝ), PopulationState (Y t) →
      (∀ i, HasDerivAt (fun s => Y s i) (V (Y t) i) t) →
      ∀ i, HasDerivAt (fun s => fractions (Y s) i)
        (projectedField ν V (Y t) i / population (Y t)) t) ∧
    ((∀ (c : ℝ), 0 < c → ∀ Y, PopulationState Y →
        V (fun i => c * Y i) = fun i => c * V Y i) →
      (∀ (c : ℝ), 0 < c → ∀ Y, PopulationState Y →
        projectedField ν V (fun i => c * Y i) =
          fun i => c * projectedField ν V Y i) ∧
      (∀ Y, PopulationState Y → normalizedVelocity V Y =
        projectedField ν V (fractions Y)) ∧
      ∀ (Y : ℝ → State n) (t : ℝ), PopulationState (Y t) →
        (∀ i, HasDerivAt (fun s => Y s i) (V (Y t) i) t) →
        ∀ i, HasDerivAt (fun s => fractions (Y s) i)
          (projectedField ν V (fractions (Y t)) i) t)

/-- Two-compartment mass-action incidence without births or deaths. -/
noncomputable def massAction (β : ℝ) (Y : State 2) : State 2 :=
  ![-β * Y 0 * Y 1, β * Y 0 * Y 1]

/-- The statement that, for `V = massAction β`: every solution of `Y' = V(Y)` on all of `ℝ` keeps
`N = Y 0 + Y 1` constant; and at a time with `β ≠ 0`, `Y ≥ 0`, `N > 0`, `N ≠ 1` and `Y 0 * Y 1 ≠ 0`,
the projected field with `ν = 0` equals `V`, `(Y 0 / N)' = -β * N * y 0 * y 1` for `y = Y / N`, and
this differs from `V(y) 0 = -β * y 0 * y 1`. -/
def MassActionLaw : Prop :=
  (∀ (β : ℝ) (Y : ℝ → State 2),
    (∀ t i, HasDerivAt (fun s => Y s i) (massAction β (Y t) i) t) →
    ∀ t, population (Y t) = population (Y 0)) ∧
  ∀ (β : ℝ) (Y : ℝ → State 2) (t : ℝ),
    β ≠ 0 → PopulationState (Y t) → population (Y t) ≠ 1 → Y t 0 * Y t 1 ≠ 0 →
    (∀ i, HasDerivAt (fun s => Y s i) (massAction β (Y t) i) t) →
    projectedField 0 (massAction β) (Y t) = massAction β (Y t) ∧
    HasDerivAt (fun s => fractions (Y s) 0)
      (-β * population (Y t) * fractions (Y t) 0 * fractions (Y t) 1) t ∧
    -β * population (Y t) * fractions (Y t) 0 * fractions (Y t) 1 ≠
      massAction β (fractions (Y t)) 0

/-- Parameters of Nill's master model. Susceptibles have indices `0,1`, infecteds index `2`.
`α, β, γ` are switching, transmission, recovery; `δ, μ` are birth and death rates;
`q` allocates susceptible births and `pI` is the infected-birth fraction. -/
structure Params where
  α : Fin 2 → ℝ
  β : Fin 2 → ℝ
  γ : Fin 2 → ℝ
  δ : State 3
  μ : State 3
  q : Fin 2 → ℝ
  pI : ℝ

/-- Nonnegative rates and birth-allocation probabilities. Shifted transmission is unrestricted. -/
def Params.Admissible (p : Params) : Prop :=
  (∀ i, 0 ≤ p.α i ∧ 0 ≤ p.β i ∧ 0 ≤ p.γ i ∧ 0 ≤ p.q i) ∧
  (∀ i, 0 ≤ p.δ i ∧ 0 ≤ p.μ i) ∧ p.q 0 + p.q 1 = 1 ∧ 0 ≤ p.pI ∧ p.pI ≤ 1

/-- Net per-capita demographic growth. -/
noncomputable def Params.netGrowth (p : Params) : State 3 := fun i => p.δ i - p.μ i

/-- `netGrowth 0 - netGrowth 2 = (δ 0 - μ 0) - (δ 2 - μ 2)`, Nill's `Δν_I` (Proposition 1); it is
the excess mortality `μ 2 - μ 0` of infecteds when `δ 0 = δ 2`. -/
noncomputable def Params.excessMortality (p : Params) : ℝ := p.netGrowth 0 - p.netGrowth 2

/-- Nill's master model (Section 3, eqs (7)–(9)): for `N = Y 0 + Y 1 + Y 2 > 0` and
`B = δ 0 * Y 0 + δ 1 * Y 1 + (1 - pI) * δ 2 * Y 2`,
`Y 0' = q 0 * B - (μ 0 + α 0 + β 0 * Y 2 / N) * Y 0 + α 1 * Y 1 + γ 0 * Y 2`,
`Y 1' = q 1 * B - (μ 1 + α 1 + β 1 * Y 2 / N) * Y 1 + α 0 * Y 0 + γ 1 * Y 2`,
`Y 2' = (β 0 * Y 0 / N + β 1 * Y 1 / N - γ 0 - γ 1 - μ 2 + pI * δ 2) * Y 2`. -/
noncomputable def Params.field (p : Params) (Y : State 3) : State 3 :=
  let B := p.δ 0 * Y 0 + p.δ 1 * Y 1 + (1 - p.pI) * p.δ 2 * Y 2
  ![p.q 0 * B - p.μ 0 * Y 0 - p.α 0 * Y 0 + p.α 1 * Y 1 + p.γ 0 * Y 2
      - p.β 0 * Y 0 * Y 2 / population Y,
    p.q 1 * B - p.μ 1 * Y 1 + p.α 0 * Y 0 - p.α 1 * Y 1 + p.γ 1 * Y 2
      - p.β 1 * Y 1 * Y 2 / population Y,
    (p.β 0 * Y 0 + p.β 1 * Y 1) * Y 2 / population Y
      - (p.γ 0 + p.γ 1) * Y 2 + (p.pI * p.δ 2 - p.μ 2) * Y 2]

/-- Parameters remaining after demographic rates are absorbed. -/
structure ReducedParams where
  α : Fin 2 → ℝ
  β : Fin 2 → ℝ
  γ : Fin 2 → ℝ

/-- `α~ = (α 0 + q 1 * δ 0, α 1 + q 0 * δ 1)`, `β~ i = β i + netGrowth 2 - netGrowth 0`,
`γ~ i = γ i + q i * (1 - pI) * δ 2`: Nill's eq. (12) with the first susceptible class's net growth
in both transmission shifts, so equal to eq. (12) when `netGrowth 0 = netGrowth 1`. -/
noncomputable def Params.shifted (p : Params) : ReducedParams :=
  { α := ![p.α 0 + p.q 1 * p.δ 0, p.α 1 + p.q 0 * p.δ 1]
    β := fun i => p.β i + p.netGrowth 2 - p.netGrowth 0
    γ := fun i => p.γ i + p.q i * (1 - p.pI) * p.δ 2 }

/-- Nill's normalized system (14), for real coefficients of either sign:
`x 0' = -α 0 * x 0 + α 1 * x 1 + γ 0 * x 2 - β 0 * x 0 * x 2`,
`x 1' = α 0 * x 0 - α 1 * x 1 + γ 1 * x 2 - β 1 * x 1 * x 2`,
`x 2' = (β 0 * x 0 + β 1 * x 1 - γ 0 - γ 1) * x 2`. -/
noncomputable def ReducedParams.field (a : ReducedParams) (x : State 3) : State 3 :=
  ![-a.α 0 * x 0 + a.α 1 * x 1 + a.γ 0 * x 2 - a.β 0 * x 0 * x 2,
    a.α 0 * x 0 - a.α 1 * x 1 + a.γ 1 * x 2 - a.β 1 * x 1 * x 2,
    (a.β 0 * x 0 + a.β 1 * x 1) * x 2 - (a.γ 0 + a.γ 1) * x 2]

/-- The population-fraction simplex, including its boundary. -/
def Simplex (x : State 3) : Prop := (∀ i, 0 ≤ x i) ∧ population x = 1

/-- A simplex-valued fraction curve solving the normalized master model on a time set. -/
def IsFractionSolution (p : Params) (J : Set ℝ) (x : ℝ → State 3) : Prop :=
  ∀ t ∈ J, Simplex (x t) ∧
    ∀ i, HasDerivAt (fun s => x s i) (normalizedVelocity p.field (x t) i) t

/-- Identity isomorphism of fractional dynamics: equal simplex fields and equal solution sets.
No equivalence of abundance trajectories is asserted. -/
def EquivalentFractionalDynamics (p r : Params) : Prop :=
  (∀ x, Simplex x → normalizedVelocity p.field x = normalizedVelocity r.field x) ∧
  ∀ (J : Set ℝ) (x : ℝ → State 3), IsFractionSolution p J x ↔ IsFractionSolution r J x

/-- Population is constant along every abundance solution defined on the whole real line. -/
def ConstantPopulation (p : Params) : Prop :=
  ∀ (Y : ℝ → State 3),
    (∀ t i, HasDerivAt (fun s => Y s i) (p.field (Y t) i) t) →
    ∀ t, population (Y t) = population (Y 0)

/-- `r` represents `p` as an SI(R)S model with infected excess mortality `d`: `r` is admissible, has
no births (`δ = 0`) and deaths only among infecteds at rate `d` (`μ = (0, 0, d)`), switching and
recovery rates `p.shifted.α` and `p.shifted.γ`, transmissions `(β 0 - β 1, 0)` of `p`, equal
susceptible net growth, excess mortality `d`, the same shifted coefficients and the same fractional
dynamics as `p` (`EquivalentFractionalDynamics p r`), and `N' = -d * Y 2` on nonnegative states with
positive population. The recovery coefficients may vanish. -/
def SIRSRepresentative (p r : Params) (d : ℝ) : Prop :=
  r.Admissible ∧ r.δ = 0 ∧ r.μ = ![0, 0, d] ∧
  r.α = p.shifted.α ∧ r.γ = p.shifted.γ ∧ r.β = ![p.β 0 - p.β 1, 0] ∧
  r.netGrowth 0 = r.netGrowth 1 ∧ r.excessMortality = d ∧
  r.shifted = p.shifted ∧ EquivalentFractionalDynamics p r ∧
  ∀ Y, PopulationState Y → population (r.field Y) = -d * Y 2

/-- **Redundancy of birth and death rates in homogeneous SIR-type models.**
The projection law records the demographic correction and fraction derivatives; the autonomous
form requires degree-one homogeneity. The mass-action example includes the necessary condition
`β ≠ 0`, in addition to nonunit population and nonzero compartment product; this example is not in
the source.

For the admissible master model with equal susceptible net growth, normalization gives exactly
the field with `p.shifted` coefficients. Models sharing these coefficients have identical
fractional fields and solution sets. This includes SIRS, SIS, and vaccination specializations
of the master model, and is the criterion for the literature identifications in Section 4.
For strictly ordered shifted transmission, the three excess-mortality cases give respectively
a constant-population representative with positive transmissions, an SI(R)S representative
with positive infected excess mortality, and a constant-population SI(R)S representative.
Variable population in the middle case means `N' = -d I`; it is strictly decreasing where
infecteds are present. Nonnegativity and positive population are explicit normalization domains.

Source: Florian Nill, "On the Redundancy of Birth and Death Rates in Homogeneous Epidemic
SIR Models", Fractal and Fractional 7 (2023), 313, Sections 2–4,
https://doi.org/10.3390/fractalfract7040313; arXiv:2302.04223, Sections 2–4,
https://doi.org/10.48550/arXiv.2302.04223. -/
public theorem_wanted demographic_redundancy (p : Params) (hP : p.Admissible)
    (hGrowth : p.netGrowth 0 = p.netGrowth 1) :
    ProjectionLaw ∧ MassActionLaw ∧
    (∀ Y, PopulationState Y →
      population (p.field Y) = ∑ i, p.netGrowth i * Y i) ∧
    (∀ Y, PopulationState Y →
      normalizedVelocity p.field Y = p.shifted.field (fractions Y)) ∧
    (∀ (Y : ℝ → State 3) (t : ℝ), PopulationState (Y t) →
      (∀ i, HasDerivAt (fun s => Y s i) (p.field (Y t) i) t) →
      Simplex (fractions (Y t)) ∧
      ∀ i, HasDerivAt (fun s => fractions (Y s) i) (p.shifted.field (fractions (Y t)) i) t) ∧
    (∀ (r : Params), r.Admissible → r.netGrowth 0 = r.netGrowth 1 →
      r.shifted = p.shifted → EquivalentFractionalDynamics p r) ∧
    (p.shifted.β 1 < p.shifted.β 0 →
      (p.excessMortality < p.β 1 → ∃ r : Params,
        r.Admissible ∧ r.δ = 0 ∧ r.μ = 0 ∧
        r.α = p.shifted.α ∧ r.γ = p.shifted.γ ∧
        (∀ i, r.β i = p.β i - p.excessMortality ∧ 0 < r.β i) ∧
        r.shifted = p.shifted ∧ EquivalentFractionalDynamics p r ∧ ConstantPopulation r) ∧
      (p.β 1 < p.excessMortality → ∃ r : Params,
        SIRSRepresentative p r (p.excessMortality - p.β 1) ∧
        0 < r.excessMortality ∧
        ∀ Y, PopulationState Y → 0 < Y 2 → population (r.field Y) < 0) ∧
      (p.excessMortality = p.β 1 → ∃ r : Params,
        SIRSRepresentative p r 0 ∧ ConstantPopulation r))

end WantedExt.Biology.DemographicRedundancyWanted
