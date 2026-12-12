/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.HouseholdReproductionNumber
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# The mean reproductive matrix of infectious units and `R₀` in structured populations

A Markovian `SIR` or `SIS` epidemic spreads in a large population whose individuals are grouped
into local units (households, partnerships, neighbourhoods on a circle). A unit containing at
least one infective is an *infectious unit*, in one of finitely many states. An infective in a
state-`i` unit next moves to a state-`j` unit with probability `P i j` (and recovers first with
probability `1 - ∑ j, P i j`), and produces on average `Φ i j` new state-`j` infectives before it
leaves state `i`. The mean reproductive matrix `M`, whose entry `M i j` is the expected number of
state-`j` infectives produced over the whole infectious period of an infective starting in state
`i`, satisfies `M = Φ + P M`, so `M = (1 - P)⁻¹ Φ = (∑ n, Pⁿ) Φ`, and `R₀` is its spectral radius.

The statements below are those of P. Neal and T. Theparod, "The basic reproduction number, `R₀`,
in structured populations", Mathematical Biosciences 315 (2019), 108224,
<https://doi.org/10.1016/j.mbs.2019.108224>; locators refer to the arXiv version
arXiv:1903.10353, <https://doi.org/10.48550/arXiv.1903.10353>.

## Main definitions

* `meanReproductiveMatrix P Φ = (1 - P)⁻¹ * Φ` and `basicReproductionNumber P Φ`, its spectral
  radius.
* `householdP`, `householdPhi`, `householdGenerationMean`: the household `SIR` model.
* `greatCircleP`, `greatCirclePhi`, `greatCircleClumpReproductionNumber`: the great circle model.
* `partnershipP`, `partnershipPhi`, `partnershipEventP`, `partnershipEventPhi`: the `SIS` model of
  a sexually transmitted infection with dynamic partnerships.
-/

@[expose] public section

namespace WantedExt.Biology.InfectiousUnitReproductionWanted

open Filter Topology Matrix
open WantedExt.Biology.Epidemiology.HouseholdReproductionNumberWanted
open Domains.Biology.Epidemiology.HouseholdReproductionNumber

/-! ### The construction -/

section Construction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **mean reproductive matrix** `M = (1 - P)⁻¹ Φ` of infectious units: `P i j` is the
probability that an infective in a state-`i` unit next moves to a state-`j` unit, and `Φ i j` the
mean number of new state-`j` infectives it creates before leaving state `i`. Then `M i j` is the
mean number of state-`j` infectives produced over the whole infectious period of an infective
starting in state `i` (Neal and Theparod 2019, Section 2.3). -/
noncomputable def meanReproductiveMatrix (P Φ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 - P)⁻¹ * Φ

/-- The **basic reproduction number** `R₀ = ρ(M)` of infectious units: the spectral radius
(largest modulus of a complex eigenvalue) of the mean reproductive matrix
`meanReproductiveMatrix P Φ` (Neal and Theparod 2019, Section 2.2). -/
noncomputable def basicReproductionNumber (P Φ : Matrix ι ι ℝ) : ℝ :=
  (spectralRadius ℂ ((meanReproductiveMatrix P Φ).map (algebraMap ℝ ℂ))).toReal

/-- The expected total size `∑ i, ∑ j, (Mⁿ) i j` of generation `n` of a multitype branching
process with mean offspring matrix `M`, started from one ancestor of each type. -/
noncomputable def expectedGenerationSize (M : Matrix ι ι ℝ) (n : ℕ) : ℝ :=
  ∑ i, ∑ j, (M ^ n) i j

/-- **The renewal identity and the Neumann series** (Neal and Theparod 2019, Section 2.3). Let `P`
have nonnegative entries and every row sum `∑ j, P i j < 1`, so that from every state the infective
recovers before its next change of state with positive probability. Then
`M = meanReproductiveMatrix P Φ` satisfies `M = Φ + P M`, it is the only matrix that does, and
`∑ n, Pⁿ Φ` converges to `M`. -/
public theorem_wanted meanReproductiveMatrix_eq_add_mul (P Φ : Matrix ι ι ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hrec : ∀ i, ∑ j, P i j < 1) :
    meanReproductiveMatrix P Φ = Φ + P * meanReproductiveMatrix P Φ ∧
      (∀ X : Matrix ι ι ℝ, X = Φ + P * X → X = meanReproductiveMatrix P Φ) ∧
      HasSum (fun n : ℕ => P ^ n * Φ) (meanReproductiveMatrix P Φ)

/-- **`R₀` as the growth rate of the generations.** Let `P` and `Φ` have nonnegative entries and
every row sum of `P` be `< 1`. With `M` the mean reproductive matrix, the expected size
`expectedGenerationSize M n` of generation `n` of the multitype branching approximation, started
from one ancestor of each type, satisfies `(expectedGenerationSize M n) ^ (1 / n) → R₀` as `n → ∞`.
Neal and Theparod (2019) derive this limit for the household model in Section 3.1. -/
public theorem_wanted tendsto_expectedGenerationSize_rpow (P Φ : Matrix ι ι ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hrec : ∀ i, ∑ j, P i j < 1) (hΦ : ∀ i j, 0 ≤ Φ i j) :
    Tendsto (fun n : ℕ => expectedGenerationSize (meanReproductiveMatrix P Φ) n ^ (1 / n : ℝ))
      atTop (𝓝 (basicReproductionNumber P Φ))

end Construction

/-! ### Households -/

section Households

/-- The infectious-unit states of a household of size `h`: `some (a, b)` for a household with
`a ≥ 1` susceptibles and `b ≥ 1` infectives (`a + b ≤ h`), and `none` for the state `(0, 1)*`
into which all households with no susceptible left are merged. -/
abbrev HouseholdState (h : ℕ) : Type :=
  Option {ab : Fin (h + 1) × Fin (h + 1) //
    1 ≤ (ab.1 : ℕ) ∧ 1 ≤ (ab.2 : ℕ) ∧ (ab.1 : ℕ) + ab.2 ≤ h}

/-- The matrix `P` of the household `SIR` model (Neal and Theparod 2019, Section 3.1):
infectives make contact with each other member of their household at rate `lamL` and recover at
rate `γ`. An infective in state `(a, b)` moves to `(a - 1, b + 1)` with probability
`a lamL / (a lamL + γ)` if `a > 1`, to `(0, 1)*` with probability `lamL / (lamL + γ)` if `a = 1`,
and to `(a, b - 1)` with probability `(b - 1) γ / (b (a lamL + γ))` if `b ≥ 2`; from `(0, 1)*` it
only recovers. -/
noncomputable def householdP (h : ℕ) (lamL γ : ℝ) :
    Matrix (HouseholdState h) (HouseholdState h) ℝ := fun s t =>
  match s, t with
  | none, _ => 0
  | some x, none => if (x.1.1 : ℕ) = 1 then lamL / (lamL + γ) else 0
  | some x, some y =>
      (if 1 < (x.1.1 : ℕ) ∧ (y.1.1 : ℕ) + 1 = x.1.1 ∧ (y.1.2 : ℕ) = x.1.2 + 1 then
          (x.1.1 : ℝ) * lamL / ((x.1.1 : ℝ) * lamL + γ) else 0) +
      (if (y.1.1 : ℕ) = x.1.1 ∧ (y.1.2 : ℕ) + 1 = x.1.2 then
          (y.1.2 : ℝ) * γ / ((x.1.2 : ℝ) * ((x.1.1 : ℝ) * lamL + γ)) else 0)

/-- The matrix `Φ` of the household `SIR` model (Neal and Theparod 2019, Section 3.1):
infectives also make global contacts at rate `lamG`, each starting a new infectious unit in state
`(h - 1, 1)`. An infective in state `(a, b)` creates on average `lamG / (b (a lamL + γ))` units of
state `(h - 1, 1)`, `a lamL / (b (a lamL + γ))` infectives of state `(a - 1, b + 1)` if `a > 1`,
and `lamL / (b (lamL + γ))` infectives of state `(0, 1)*` if `a = 1`; an infective in `(0, 1)*`
creates on average `lamG / γ` units of state `(h - 1, 1)`. -/
noncomputable def householdPhi (h : ℕ) (lamG lamL γ : ℝ) :
    Matrix (HouseholdState h) (HouseholdState h) ℝ := fun s t =>
  match s, t with
  | none, none => 0
  | none, some y => if (y.1.1 : ℕ) + 1 = h ∧ (y.1.2 : ℕ) = 1 then lamG / γ else 0
  | some x, none => if (x.1.1 : ℕ) = 1 then lamL / ((x.1.2 : ℝ) * (lamL + γ)) else 0
  | some x, some y =>
      (if 1 < (x.1.1 : ℕ) ∧ (y.1.1 : ℕ) + 1 = x.1.1 ∧ (y.1.2 : ℕ) = x.1.2 + 1 then
          (x.1.1 : ℝ) * lamL / ((x.1.2 : ℝ) * ((x.1.1 : ℝ) * lamL + γ)) else 0) +
      (if (y.1.1 : ℕ) + 1 = h ∧ (y.1.2 : ℕ) = 1 then
          lamG / ((x.1.2 : ℝ) * ((x.1.1 : ℝ) * lamL + γ)) else 0)

/-- Expected numbers of cases per household generation still to come in the within-household
Markov `SIR` epidemic, from `a` susceptibles and `b g` infectives of household generation `g`
(an infective infected by one of generation `g` belongs to generation `g + 1`), using at most
`fuel` further events. Each infective infects each susceptible at rate `lamL` and recovers at
rate `γ`; the next event is an infection by generation `g` with probability proportional to
`a lamL (b g)`, or a recovery in generation `g` with probability proportional to `γ (b g)`.
An infection by the last generation `h - 1` is not counted, as it cannot occur from the initial
state of `householdGenerationMean`. -/
noncomputable def householdGenerationCases (h : ℕ) (lamL γ : ℝ) :
    ℕ → ℕ → (Fin h → ℕ) → Fin h → ℝ
  | 0, _, _ => 0
  | fuel + 1, a, b =>
      let rate : ℝ := (∑ g, (b g : ℝ)) * ((a : ℝ) * lamL + γ)
      if rate = 0 then 0 else
        ∑ g : Fin h,
          ((if hg : (g : ℕ) + 1 < h then
              ((a : ℝ) * lamL * (b g : ℝ) / rate) •
                (Pi.single (⟨(g : ℕ) + 1, hg⟩ : Fin h) (1 : ℝ) +
                  householdGenerationCases h lamL γ fuel (a - 1)
                    (Function.update b ⟨(g : ℕ) + 1, hg⟩ (b ⟨(g : ℕ) + 1, hg⟩ + 1)))
            else 0) +
            (γ * (b g : ℝ) / rate) •
              householdGenerationCases h lamL γ fuel a (Function.update b g (b g - 1)))

/-- The mean numbers `μ_i` (`i < h`) of cases in generation `i` of the within-household Markov
`SIR` epidemic started by one infective (generation `0`) among `h - 1` susceptibles. Every event
lowers twice the number of susceptibles plus the number of infectives, which starts at
`2 h - 1`, so `2 h` events suffice. -/
noncomputable def householdGenerationMean (h : ℕ) (lamL γ : ℝ) : Fin h → ℝ := fun i =>
  (if (i : ℕ) = 0 then 1 else 0) +
    householdGenerationCases h lamL γ (2 * h) (h - 1) (fun g => if (g : ℕ) = 0 then 1 else 0) i

/-- **Households: `R₀` is the generation-based household reproduction number** (Neal and
Theparod 2019, Section 3.1, Lemmas 3.1–3.2). In households of size `h ≥ 2` with global contact rate
`lamG > 0`, contact rate `lamL > 0` with each other household member and recovery rate `γ > 0`,
`R₀` of the mean reproductive matrix of infectious-unit states equals the spectral radius of the
matrix `A` of Pellis, Ball and Trapman (2012), `householdMatrix μ_G μ`, with `μ_G = lamG / γ` and
`μ` the mean generation sizes `householdGenerationMean h lamL γ` of the household epidemic. -/
public theorem_wanted household_basicReproductionNumber {h : ℕ} (hh : 2 ≤ h)
    {lamG lamL γ : ℝ} (hG : 0 < lamG) (hL : 0 < lamL) (hγ : 0 < γ) :
    basicReproductionNumber (householdP h lamL γ) (householdPhi h lamG lamL γ) =
      spectralRadiusReal (householdMatrix (lamG / γ) (householdGenerationMean h lamL γ))

end Households

/-! ### The great circle model -/

section GreatCircle

/-- The matrix `P` of the great circle `SIR` model (Neal and Theparod 2019, Section 3.3), with types
ordered by `2, 1, 0` susceptible neighbours: each neighbour is contacted at rate `lamL`, recovery is
at rate `γ`, and an infective with `k` susceptible neighbours next infects one of them with
probability `k lamL / (k lamL + γ)`. -/
noncomputable def greatCircleP (lamL γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 2 * lamL / (2 * lamL + γ), 0;
     0, 0, lamL / (lamL + γ);
     0, 0, 0]

/-- The matrix `Φ` of the great circle `SIR` model (Neal and Theparod 2019, Section 3.3): an
infective with `k` susceptible neighbours makes on average `lamG / (k lamL + γ)` global contacts,
each creating an infective with two susceptible neighbours, before its next event, and infects a
neighbour, who then has one susceptible neighbour, with probability `k lamL / (k lamL + γ)`. The
source prints the entry `lamL / (lamL + γ)` of the second row in the third column; a neighbour
infected by an infective with one susceptible neighbour has one susceptible neighbour itself, and
the source's own mean reproductive matrix, whose second row is `(μ_G, p_L, 0)`, needs it in the
second column. -/
noncomputable def greatCirclePhi (lamG lamL γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![lamG / (2 * lamL + γ), 2 * lamL / (2 * lamL + γ), 0;
     lamG / (lamL + γ), lamL / (lamL + γ), 0;
     lamG / γ, 0, 0]

/-- The clump threshold `R* = μ_G (1 + p_L) / (1 - p_L)` of the great circle model, with
`μ_G = lamG / γ` and `p_L = lamL / (lamL + γ)` (Neal and Theparod 2019, Section 3.3, citing Ball
and Neal 2002, Eq. (3.12)). -/
noncomputable def greatCircleClumpReproductionNumber (lamG lamL γ : ℝ) : ℝ :=
  lamG / γ * (1 + lamL / (lamL + γ)) / (1 - lamL / (lamL + γ))

/-- **The great circle model** (Neal and Theparod 2019, Section 3.3). For
global contact rate `lamG > 0`, neighbour contact rate `lamL > 0` and recovery rate `γ > 0`, with
`μ_G = lamG / γ` and `p_L = lamL / (lamL + γ)`, `R₀` solves `s² - (μ_G + p_L) s - μ_G p_L = 0`,
`R₀ = (p_L + μ_G + √((p_L + μ_G)² + 4 p_L μ_G)) / 2`, and `R₀` is below, equal to or above `1`
exactly when the clump threshold `R*` is. -/
public theorem_wanted greatCircle_basicReproductionNumber {lamG lamL γ : ℝ}
    (hG : 0 < lamG) (hL : 0 < lamL) (hγ : 0 < γ) :
    let μG := lamG / γ
    let pL := lamL / (lamL + γ)
    let R₀ := basicReproductionNumber (greatCircleP lamL γ) (greatCirclePhi lamG lamL γ)
    let Rstar := greatCircleClumpReproductionNumber lamG lamL γ
    R₀ ^ 2 - (μG + pL) * R₀ - μG * pL = 0 ∧
      R₀ = (pL + μG + Real.sqrt ((pL + μG) ^ 2 + 4 * pL * μG)) / 2 ∧
      (R₀ < 1 ↔ Rstar < 1) ∧ (R₀ = 1 ↔ Rstar = 1) ∧ (1 < R₀ ↔ 1 < Rstar)

end GreatCircle

/-! ### An `SIS` sexually transmitted infection with dynamic partnerships -/

section Partnerships

/-- The steady-state fraction `σ = (-δ + √(δ² + 4 δ α)) / (2 α)` of single individuals, the
positive root of `σ² α = δ (1 - σ)`, when singles seek partners at rate `α / 2` and partnerships
dissolve at rate `δ` (Neal and Theparod 2019, Section 3.2.1). -/
noncomputable def singleFraction (α δ : ℝ) : ℝ :=
  (-δ + Real.sqrt (δ ^ 2 + 4 * δ * α)) / (2 * α)

/-- The matrix `P` of the partnership `SIS` model (Neal and Theparod 2019, Section 3.2.2), with
types: a single infective, an infective with a susceptible partner, an infective with an infective
partner. Singles form partnerships at rate `α σ`, `σ = singleFraction α δ`, partnerships dissolve at
rate `δ`, an infective infects its partner at rate `β`, and each infective recovers at rate `γ`. -/
noncomputable def partnershipP (α δ β γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := α * singleFraction α δ
  !![0, s / (s + γ), 0;
     δ / (δ + β + γ), 0, β / (δ + β + γ);
     δ / (δ + 2 * γ), γ / (δ + 2 * γ), 0]

/-- The matrix `Φ` of the partnership `SIS` model (Neal and Theparod 2019, Section 3.2.2): besides
infecting its partner, a single infective has casual contacts with singles at rate `ω σ` and with
partnered individuals at rate `ρ ω σ`, and a partnered infective at rates `ρ ω σ` and `ρ² ω σ`; a
casual contact with a single creates a single infective and one with a partnered individual creates
an infective with a susceptible partner. -/
noncomputable def partnershipPhi (α δ β γ ω ρ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let σ := singleFraction α δ
  let s := α * σ
  !![ω * σ / (s + γ), ρ * ω * σ / (s + γ), 0;
     ρ * ω * σ / (δ + β + γ), ρ ^ 2 * ω * σ / (δ + β + γ), β / (δ + β + γ);
     ρ * ω * σ / (δ + 2 * γ), ρ ^ 2 * ω * σ / (δ + 2 * γ), 0]

/-- The matrix `Pᴱ` of the partnership `SIS` model computed event by event, casual contacts included
as events that leave the type unchanged (Neal and Theparod 2019, Section 3.2.2), with
`c = ω (1 - (1 - ρ) (1 - σ))`. -/
noncomputable def partnershipEventP (α δ β γ ω ρ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let σ := singleFraction α δ
  let s := α * σ
  let c := ω * (1 - (1 - ρ) * (1 - σ))
  !![c / (s + c + γ), s / (s + c + γ), 0;
     δ / (δ + ρ * c + β + γ), ρ * c / (δ + ρ * c + β + γ), β / (δ + ρ * c + β + γ);
     δ / (δ + ρ * c + 2 * γ), γ / (δ + ρ * c + 2 * γ), ρ * c / (δ + ρ * c + 2 * γ)]

/-- The matrix `Φᴱ` of the partnership `SIS` model computed event by event (Neal and Theparod
2019, Section 3.2.2), with `c = ω (1 - (1 - ρ) (1 - σ))`. -/
noncomputable def partnershipEventPhi (α δ β γ ω ρ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let σ := singleFraction α δ
  let s := α * σ
  let c := ω * (1 - (1 - ρ) * (1 - σ))
  !![ω * σ / (s + c + γ), ρ * ω * σ / (s + c + γ), 0;
     ρ * ω * σ / (δ + ρ * c + β + γ), ρ ^ 2 * ω * σ / (δ + ρ * c + β + γ),
       β / (δ + ρ * c + β + γ);
     ρ * ω * σ / (δ + ρ * c + 2 * γ), ρ ^ 2 * ω * σ / (δ + ρ * c + 2 * γ), 0]

/-- **Event-by-event and sojourn constructions agree** in the partnership `SIS` model (Neal and
Theparod 2019, Section 3.2.2): for `α, δ, β, γ > 0`, `ω ≥ 0` and `0 ≤ ρ ≤ 1`,
`(1 - Pᴱ)⁻¹ Φᴱ = (1 - P)⁻¹ Φ`. -/
public theorem_wanted partnership_meanReproductiveMatrix_event {α δ β γ ω ρ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ) (hω : 0 ≤ ω) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    meanReproductiveMatrix (partnershipEventP α δ β γ ω ρ) (partnershipEventPhi α δ β γ ω ρ) =
      meanReproductiveMatrix (partnershipP α δ β γ) (partnershipPhi α δ β γ ω ρ)

/-- **Partnership transmission only** (Neal and Theparod 2019, Section 3.2.2). With
no casual contacts (`ω = 0`), for `α, δ, β, γ > 0` and `σ = singleFraction α δ`,
`R₀ = β (α σ (δ + γ) + γ²) / (γ (α σ + δ + γ) (β + δ + 2 γ))`. -/
public theorem_wanted partnership_basicReproductionNumber_of_omega_eq_zero {α δ β γ : ℝ}
    (ρ : ℝ) (hα : 0 < α) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ) :
    basicReproductionNumber (partnershipP α δ β γ) (partnershipPhi α δ β γ 0 ρ) =
      β * (α * singleFraction α δ * (δ + γ) + γ ^ 2) /
        (γ * (α * singleFraction α δ + δ + γ) * (β + δ + 2 * γ))

/-- **`R₀` is the largest root of a cubic** in the partnership `SIS` model with casual contacts
(Neal and Theparod 2019, Section 3.2.2): for `α, δ, β, γ > 0`, `ω ≥ 0` and `0 ≤ ρ ≤ 1`, `R₀` is a
root of the characteristic polynomial (of degree `3`) of the mean reproductive matrix, and every
real root is at most `R₀`. -/
public theorem_wanted partnership_basicReproductionNumber_isRoot {α δ β γ ω ρ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ) (hω : 0 ≤ ω) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    let M := meanReproductiveMatrix (partnershipP α δ β γ) (partnershipPhi α δ β γ ω ρ)
    let R₀ := basicReproductionNumber (partnershipP α δ β γ) (partnershipPhi α δ β γ ω ρ)
    M.charpoly.IsRoot R₀ ∧ ∀ s : ℝ, M.charpoly.IsRoot s → s ≤ R₀

end Partnerships

end WantedExt.Biology.InfectiousUnitReproductionWanted
