/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Phase transitions of migration-contagion processes

Customers migrate between the stations of a closed network of `·/M/∞` queues: each customer
leaves its station at rate `μ` and joins a uniformly random station. A customer is susceptible or
infected; in a station holding `y` infected customers a susceptible customer becomes infected at
rate `α y`, and an infected customer recovers at rate `β`. The density `η` is the mean number of
customers per station. Baccelli, Foss and Shneer study the limit of many stations under the
thermodynamic propagation-of-chaos ansatz: stations evolve independently, and each receives
independent Poisson streams of susceptible and infected customers, at rates `μ E[X]` and `μ E[Y]`
for the mean numbers `E[X]` of susceptible and `E[Y]` of infected customers in a station.

* `IsStationaryLaw` is the global-balance equation of one station with Poisson inputs, written
  with the net probability flow `netFlow`; `IsSISLimitStationary` and `IsSISLimitTrajectory` are
  the stationary regimes and the trajectories of the station of the SIS thermodynamic limit
  under the ansatz, and `SISSurvives` and `SISStronglyExtinct` are survival and strong
  extinction (Definition 3).
* `IsAIRLimitStationary` and `AIRSurvives` are the stationary regimes and survival of the
  averaged-infection-rate (AIR) limit, in which a susceptible customer is infected at rate
  `α E[Y]`.
* `migration_contagion_thresholds` states Corollaries 13, 15 and 17 and Theorems 19, 20 and 22:
  a critical density `η_c` with explicit bounds, at which the fixed-point equation `g(p) = p` of
  the open SIS reactor acquires a positive solution and the limit passes from strong extinction
  to survival, and thresholds in the infection and recovery rates; and Theorem 23 for the AIR
  limit.

Source: F. Baccelli, S. Foss and V. Shneer, "Migration-contagion processes", Advances in
Applied Probability 56(1) (2024), 71–105, doi:10.1017/apr.2023.17; read as arXiv:2208.03512v1,
Sections 2, 6 and 7 and Appendix 12.5, whose numbering is used here.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace WantedExt.Biology.Epidemiology.MigrationContagionWanted

open Filter Set Topology
open scoped ENNReal

/-- **Poisson weight.** The probability `e^{-m} m^n / n!` that a Poisson random variable of mean
`m` equals `n`; Baccelli, Foss and Shneer use such laws for the number of customers of a station
(Section 3.1) and in Theorem 23. -/
noncomputable def poissonWeight (m : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-m) * m ^ n / (n.factorial : ℝ)

/-- **Net probability flow into a state of a two-type station.** A station holds `x` susceptible
and `y` infected customers. Susceptible customers arrive at rate `aS` and infected customers at
rate `aI`; each customer leaves at rate `μ`; the station moves from `(x, y)` to `(x - 1, y + 1)`
(an infection) at rate `infection x y`, and each infected customer recovers at rate `β`. For a
law `π` on the states, this is the probability flow into `(x, y)` minus the flow out of it:
`aS π(x - 1, y) + aI π(x, y - 1) + μ (x + 1) π(x + 1, y) + μ (y + 1) π(x, y + 1)
+ infection (x + 1) (y - 1) π(x + 1, y - 1) + β (y + 1) π(x - 1, y + 1)
- (aS + aI + μ (x + y) + infection x y + β y) π(x, y)`, where the terms with `x - 1` (resp.
`y - 1`) are present only when `x ≥ 1` (resp. `y ≥ 1`). These are the dynamics of the open
reactors of Baccelli, Foss and Shneer (Sections 2.1.1 and 2.1.2). -/
noncomputable def netFlow (aS aI μ β : ℝ) (infection : ℕ → ℕ → ℝ) (π : ℕ × ℕ → ℝ) (x y : ℕ) :
    ℝ :=
  (if 0 < x then aS * π (x - 1, y) else 0) +
    (if 0 < y then aI * π (x, y - 1) else 0) +
    μ * ((x : ℝ) + 1) * π (x + 1, y) + μ * ((y : ℝ) + 1) * π (x, y + 1) +
    (if 0 < y then infection (x + 1) (y - 1) * π (x + 1, y - 1) else 0) +
    (if 0 < x then β * ((y : ℝ) + 1) * π (x - 1, y + 1) else 0) -
    (aS + aI + μ * ((x : ℝ) + y) + infection x y + β * y) * π (x, y)

/-- **Stationary law of a two-type station.** A law `π` on the pairs `(x, y)` of numbers of
susceptible and infected customers is stationary for the station of `netFlow` (Poisson arrivals
of susceptible and infected customers at rates `aS` and `aI`, departures at rate `μ` per
customer, infections at rate `infection x y` and recoveries at rate `β` per infected customer)
when it is a probability distribution with zero net flow into every state (global balance): the
steady state of the reactors of Baccelli, Foss and Shneer (Sections 2.1.1 and 2.1.2). -/
def IsStationaryLaw (aS aI μ β : ℝ) (infection : ℕ → ℕ → ℝ) (π : ℕ × ℕ → ℝ) : Prop :=
  (∀ s, 0 ≤ π s) ∧ HasSum π 1 ∧ ∀ x y : ℕ, netFlow aS aI μ β infection π x y = 0

/-- **The SIS infection rate.** In the SIS reactor a station with `x` susceptible and `y`
infected customers sees infections at rate `α x y`: each susceptible customer is infected at rate
`α` times the number of infected customers present (Baccelli, Foss and Shneer, Section 2.1.1). -/
def sisInfection (α : ℝ) (x y : ℕ) : ℝ := α * x * y

/-- **Mean number of susceptible customers** `E[X] = ∑ x π(x, y)` under a law `π`, the mean of
the number `X` of susceptible customers of Baccelli, Foss and Shneer (Section 2.1.1). -/
noncomputable def meanSusceptible (π : ℕ × ℕ → ℝ) : ℝ := ∑' s : ℕ × ℕ, (s.1 : ℝ) * π s

/-- **Mean number of infected customers** `E[Y] = ∑ y π(x, y)` under a law `π`, the mean of the
number `Y` of infected customers of Baccelli, Foss and Shneer (Section 2.1.1). -/
noncomputable def meanInfected (π : ℕ × ℕ → ℝ) : ℝ := ∑' s : ℕ × ℕ, (s.2 : ℝ) * π s

/-- **Finite means.** The series defining `E[X]` and `E[Y]` converge, so that the means used by
Baccelli, Foss and Shneer (Sections 2.3 and 6.1) are those of `π`. -/
def HasFiniteMeans (π : ℕ × ℕ → ℝ) : Prop :=
  Summable (fun s : ℕ × ℕ => (s.1 : ℝ) * π s) ∧ Summable (fun s : ℕ × ℕ => (s.2 : ℝ) * π s)

/-- **Output fraction of infected customers of the open SIS reactor.** In the steady state of a
reactor fed at total rate `λ > 0`, customers leave at rate `μ` each, so the fraction of infected
customers among departures is `p_o = μ E[Y] / λ` (Section 6.1.1). -/
noncomputable def outputInfectedFraction (lam μ : ℝ) (π : ℕ × ℕ → ℝ) : ℝ :=
  μ * meanInfected π / lam

/-- **The constant `κ` of the upper bound** (Lemma 14, Eq. (34)):
`κ = 2 α μ / (2 (μ + β) (α + 2 μ + β) - α β)`. -/
noncomputable def kappa (μ α β : ℝ) : ℝ :=
  2 * α * μ / (2 * (μ + β) * (α + 2 * μ + β) - α * β)

/-- **Stationary regime of the SIS thermodynamic limit.** Under the propagation-of-chaos ansatz a
station of the SIS thermodynamic limit with density `η` receives Poisson streams of susceptible and
infected customers at rates `μ E[X]` and `μ E[Y]`. A stationary regime is a law `π` with finite
means `E[X] + E[Y] = η` that is stationary for the SIS reactor with these input rates
(Sections 2.3 and 6.1). -/
def IsSISLimitStationary (η μ α β : ℝ) (π : ℕ × ℕ → ℝ) : Prop :=
  HasFiniteMeans π ∧ meanSusceptible π + meanInfected π = η ∧
    IsStationaryLaw (μ * meanSusceptible π) (μ * meanInfected π) μ β (sisInfection α) π

/-- **Survival in the SIS thermodynamic limit** (Definition 3). The limit with density `η > 0`
has a stationary regime in which the fraction `E[Y] / η` of infected customers lies strictly
between `0` and `1`. -/
def SISSurvives (η μ α β : ℝ) : Prop :=
  ∃ π, IsSISLimitStationary η μ α β π ∧ 0 < meanInfected π / η ∧ meanInfected π / η < 1

/-- **Trajectory of the SIS thermodynamic limit.** Under the propagation-of-chaos ansatz a
station of the SIS thermodynamic limit with density `η` evolves as a non-homogeneous Markov
process (Appendix 12.5): `P t` is the law of its state at time `t ≥ 0`, the total number of
customers at time `0` is Poisson with mean `η`, every `P t` is a probability distribution with
finite means, and `P t` solves the forward equations of the SIS reactor whose input rates at time
`t` are `μ E_t[X]` for susceptible and `μ E_t[Y]` for infected customers, the means taken under
`P t` (right derivatives at `t = 0`). -/
def IsSISLimitTrajectory (η μ α β : ℝ) (P : ℝ → ℕ × ℕ → ℝ) : Prop :=
  (∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), P 0 (k, n - k) = poissonWeight η n) ∧
    (∀ t, 0 ≤ t → (∀ s, 0 ≤ P t s) ∧ HasSum (P t) 1 ∧ HasFiniteMeans (P t)) ∧
    ∀ x y : ℕ, ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun u => P u (x, y))
        (netFlow (μ * meanSusceptible (P t)) (μ * meanInfected (P t)) μ β (sisInfection α) (P t)
          x y) (Ici 0) t

/-- **Strong extinction in the SIS thermodynamic limit** (Definition 3). From every initial law
whose total number of customers is Poisson with mean `η`, the limit converges to a regime without
infected customers: the probability `∑ₓ P t (x, 0)` that a station holds no infected customer
tends to `1`. -/
def SISStronglyExtinct (η μ α β : ℝ) : Prop :=
  ∀ P : ℝ → ℕ × ℕ → ℝ, IsSISLimitTrajectory η μ α β P →
    Tendsto (fun t => ∑' x : ℕ, P t (x, 0)) atTop (𝓝 1)

/-- **Stationary regime of the AIR thermodynamic limit.** In the averaged-infection-rate (AIR)
limit with density `η`, under its propagation-of-chaos ansatz, a station receives Poisson streams
of susceptible and infected customers at rates `μ E[X]` and `μ E[Y]`, and each susceptible
customer is infected at the constant rate `α E[Y]`, the network-averaged infection pressure. A
stationary regime is a law `π` with finite means `E[X] + E[Y] = η` that is stationary for the
station with these rates (Sections 2.1.2, 2.3.2 and 7). -/
def IsAIRLimitStationary (η μ α β : ℝ) (π : ℕ × ℕ → ℝ) : Prop :=
  HasFiniteMeans π ∧ meanSusceptible π + meanInfected π = η ∧
    IsStationaryLaw (μ * meanSusceptible π) (μ * meanInfected π) μ β
      (fun x _ => α * meanInfected π * x) π

/-- **Survival in the AIR thermodynamic limit** (Definition 3). The limit with density `η > 0` has
a stationary regime in which the fraction `E[Y] / η` of infected customers lies strictly between
`0` and `1`; weak extinction is the absence of such a regime. -/
def AIRSurvives (η μ α β : ℝ) : Prop :=
  ∃ π, IsAIRLimitStationary η μ α β π ∧ 0 < meanInfected π / η ∧ meanInfected π / η < 1

/-- **Thresholds of migration-contagion processes** (Baccelli, Foss and Shneer, Corollaries 13,
15 and 17, Theorems 19, 20, 22 and 23).

1. *Density threshold of the SIS process.* Let `μ, α, β > 0`. There is a critical density `η_c`
   with `β / (2 μ + 5 β) ≤ η_c ≤ (1 / κ) β / (μ + β)`, where
   `κ = 2 α μ / (2 (μ + β) (α + 2 μ + β) - α β)`, such that for every density `η > 0` the
   following holds. Feed the open SIS reactor at total rate `λ = η μ`, each arrival being infected
   with probability `p`, let `π p` be a stationary law for every `p ∈ [0, 1]`, and let
   `g(p) = μ E[Y] / λ` be the fraction of infected customers among departures. Then `g` has a
   right derivative `g'(0)` at `0`; `g'(0) ≤ 1` iff `0` is the only fixed point of `g` in
   `[0, 1]` iff `η ≤ η_c`; and `g'(0) > 1` iff the fixed points of `g` in `[0, 1]` are exactly
   `0` and one `p* > 0` iff `η > η_c`. Under the propagation-of-chaos ansatz, the SIS
   thermodynamic limit survives if `η > η_c` and goes strongly extinct if `η ≤ η_c`.
2. *Infection-rate threshold.* Let `η, μ, β > 0`. There is `α_c ∈ [0, ∞]` such that, for every
   `α > 0`, the SIS thermodynamic limit survives iff `α > α_c`, and goes strongly extinct if
   `α ≤ α_c`.
3. *Recovery-rate threshold.* Let `η, μ, α > 0`. There is `β_c ∈ [0, ∞]` such that, for every
   `β > 0`, the SIS thermodynamic limit survives iff `β < β_c`, and goes strongly extinct if
   `β ≥ β_c`.
4. *Density threshold of the AIR process.* Let `μ, α, β > 0`. Under the AIR propagation-of-chaos
   ansatz there is a threshold `η_c^{(a)}` such that, for every density `η > 0`, there is weak
   extinction if `η ≤ η_c^{(a)}` and survival if `η > η_c^{(a)}`; and in every stationary regime
   with a fraction of infected customers strictly between `0` and `1`, the numbers `X` of
   susceptible and `Y` of infected customers in a station are independent Poisson variables with
   `E[X] = β / α` and `E[Y] = η - β / α`.

Source: F. Baccelli, S. Foss and V. Shneer, "Migration-contagion processes", Advances in Applied
Probability 56(1) (2024), 71–105, doi:10.1017/apr.2023.17; read as arXiv:2208.03512v1, Section 6,
Eq. (29), Corollaries 13, 15 and 17, Theorems 19, 20 and 22, and Section 7, Theorem 23. -/
theorem_wanted migration_contagion_thresholds :
    (∀ μ α β : ℝ, 0 < μ → 0 < α → 0 < β →
      ∃ ηc : ℝ, β / (2 * μ + 5 * β) ≤ ηc ∧ ηc ≤ 1 / kappa μ α β * (β / (μ + β)) ∧
        ∀ η : ℝ, 0 < η →
          (∀ π : ℝ → ℕ × ℕ → ℝ,
            (∀ p ∈ Icc (0 : ℝ) 1,
              IsStationaryLaw (η * μ * (1 - p)) (η * μ * p) μ β (sisInfection α) (π p)) →
            ∃ d : ℝ,
              HasDerivWithinAt (fun p => outputInfectedFraction (η * μ) μ (π p)) d (Icc 0 1) 0 ∧
              (d ≤ 1 ↔
                {p ∈ Icc (0 : ℝ) 1 | outputInfectedFraction (η * μ) μ (π p) = p} = {0}) ∧
              ({p ∈ Icc (0 : ℝ) 1 | outputInfectedFraction (η * μ) μ (π p) = p} = {0} ↔
                η ≤ ηc) ∧
              (1 < d ↔ ∃ pstar : ℝ, 0 < pstar ∧
                {p ∈ Icc (0 : ℝ) 1 | outputInfectedFraction (η * μ) μ (π p) = p} =
                  {0, pstar}) ∧
              ((∃ pstar : ℝ, 0 < pstar ∧
                {p ∈ Icc (0 : ℝ) 1 | outputInfectedFraction (η * μ) μ (π p) = p} =
                  {0, pstar}) ↔ ηc < η)) ∧
          (ηc < η → SISSurvives η μ α β) ∧ (η ≤ ηc → SISStronglyExtinct η μ α β)) ∧
    (∀ η μ β : ℝ, 0 < η → 0 < μ → 0 < β →
      ∃ αc : ℝ≥0∞, ∀ α : ℝ, 0 < α →
        (SISSurvives η μ α β ↔ αc < ENNReal.ofReal α) ∧
          (ENNReal.ofReal α ≤ αc → SISStronglyExtinct η μ α β)) ∧
    (∀ η μ α : ℝ, 0 < η → 0 < μ → 0 < α →
      ∃ βc : ℝ≥0∞, ∀ β : ℝ, 0 < β →
        (SISSurvives η μ α β ↔ ENNReal.ofReal β < βc) ∧
          (βc ≤ ENNReal.ofReal β → SISStronglyExtinct η μ α β)) ∧
    (∀ μ α β : ℝ, 0 < μ → 0 < α → 0 < β →
      ∃ ηc : ℝ, ∀ η : ℝ, 0 < η →
        (η ≤ ηc → ¬ AIRSurvives η μ α β) ∧ (ηc < η → AIRSurvives η μ α β) ∧
          ∀ π : ℕ × ℕ → ℝ, IsAIRLimitStationary η μ α β π →
            0 < meanInfected π / η → meanInfected π / η < 1 →
              meanSusceptible π = β / α ∧ meanInfected π = η - β / α ∧
                ∀ x y : ℕ, π (x, y) = poissonWeight (β / α) x * poissonWeight (η - β / α) y)

end WantedExt.Biology.Epidemiology.MigrationContagionWanted
