/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Defs

/-!
# Identifiability and observability of the SIR model with quarantine

For a population of known size `N`, the SIQR model splits it into susceptibles `S`, infected
individuals `I` that have not been identified, infected individuals `Q` placed in quarantine and
recovered individuals `R`, with transmission rate `β`, recovery rate `ρ` (the same for `I` and
`Q`) and rate `α` of placement in quarantine:

  `S' = -β S I / (N - Q)`,  `I' = β S I / (N - Q) - (ρ + α) I`,  `Q' = α I - ρ Q`,
  `R' = ρ I + ρ Q`

(`IsSolution`). The simplified model (`IsSimplifiedSolution`) puts `N` in place of `N - Q`, which
makes `(S, I, Q + R)` a solution of the Kermack–McKendrick SIR system with removal rate `ρ + α`
(`MathlibExt.Biology.Epidemiology.SIR.IsSolution`). The observation is `y = (α I, Q)`
(`observation`): the flow of infected individuals placed in quarantine, and the size of the
quarantined population. Started from `(N - ε, ε, 0, 0)` with `ε ∈ (0, N)` (`HasInitialState`),
both models are identifiable and observable (`IdentifiableObservable`): on some time window
`[0, t]` with `t > 0` the observation determines the parameters `α`, `β`, `ρ` and the initial
size `ε`.

## Conventions

* Assumption 1 of the source, `R₀ = β / (ρ + α) > 1` with `α, β, ρ > 0`, is a standing hypothesis
  on the parameters of the models; `IsAdmissible` carries it, so the injectivity asked for here is
  injectivity on the admissible parameters. Definition 1 of the source writes the parameter domain
  as `(ℝ_{>0})³`, and the proof of Proposition 1 uses Assumption 1 to pick the root of a quadratic
  that reconstructs `α`.
* Injectivity is phrased as a relation between two trajectories of the Cauchy problem rather than
  through a map defined on the parameters. This needs no solution operator; existence and
  uniqueness for the Cauchy problem are classical and are not asserted here.
* Division is Lean's, so `N - Q t = 0` would give `0` in the first two laws of `IsSolution`; along
  the trajectories of the identifiability statements `Q` stays below `N`.
* The observer of the source's Proposition 3 is not stated here. Its error decay is established
  for the linear systems that the source substitutes for the output dynamics "as far as `S/N`
  remains close to `1`", and the source gives no precise hypothesis under which the error of that
  observer for the models themselves decays.

## References

* F. Hamelin, A. Iggidr, A. Rapaport, G. Sallet and M. O. Souza, *Identifiability and
  observability of the SIR model with quarantine*, arXiv:2103.04614 (2021), Sections 2 and 3 (the
  systems (1) and (2), Assumption 1, the observation (3) and Definition 1), Section 4
  (Proposition 1) and Section 5 (Proposition 2), <https://doi.org/10.48550/arXiv.2103.04614>.
* F. Hamelin, A. Iggidr, A. Rapaport, G. Sallet and M. Souza, *About the identifiability and
  observability of the SIR epidemic model with quarantine*, IFAC-PapersOnLine 56 (2023),
  4025–4030, <https://doi.org/10.1016/j.ifacol.2023.10.1384>.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SIRQuarantineIdentifiabilityWanted

open Set

/-- **Admissible parameters** (Hamelin, Iggidr, Rapaport, Sallet and Souza, Section 2,
Assumption 1). The rate `α` of placement in quarantine, the transmission rate `β` and the
recovery rate `ρ` are positive, and the reproduction number `R₀ = β / (ρ + α)` is larger
than `1`. -/
def IsAdmissible (α β ρ : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ 0 < ρ ∧ 1 < β / (ρ + α)

/-- **The SIR model with quarantine** (Hamelin, Iggidr, Rapaport, Sallet and Souza, Section 2,
system (1)). In a population of size `N`, `(S, I, Q, R)` solves

  `S' = -β S I / (N - Q)`,  `I' = β S I / (N - Q) - (ρ + α) I`,  `Q' = α I - ρ Q`,
  `R' = ρ I + ρ Q`

for all times `t ≥ 0`, with transmission rate `β`, recovery rate `ρ` and rate `α` of placement in
quarantine: the infected individuals that are not in quarantine mix with the susceptibles in the
population `N - Q` of individuals that are not in quarantine. -/
structure IsSolution (N α β ρ : ℝ) (S I Q R : ℝ → ℝ) : Prop where
  /-- Susceptibles are infected at rate `β S I / (N - Q)`. -/
  hasDerivAt_susceptible : ∀ t, 0 ≤ t → HasDerivAt S (-(β * S t * I t / (N - Q t))) t
  /-- Infected individuals that are not in quarantine gain new infections and leave at rate
  `ρ + α`, by recovery or by placement in quarantine. -/
  hasDerivAt_infected :
    ∀ t, 0 ≤ t → HasDerivAt I (β * S t * I t / (N - Q t) - (ρ + α) * I t) t
  /-- Quarantined individuals arrive at rate `α I` and recover at rate `ρ`. -/
  hasDerivAt_quarantined : ∀ t, 0 ≤ t → HasDerivAt Q (α * I t - ρ * Q t) t
  /-- Recovered individuals accumulate at rate `ρ I + ρ Q`. -/
  hasDerivAt_recovered : ∀ t, 0 ≤ t → HasDerivAt R (ρ * I t + ρ * Q t) t

/-- **The simplified SIR model with quarantine** (Hamelin, Iggidr, Rapaport, Sallet and Souza,
Section 2, system (2)): the model of `IsSolution` with the mixing population `N - Q` replaced by
the total population `N`. In a population of size `N`, the susceptibles, the infected individuals
that are not in quarantine and the individuals removed from them, `(S, I, Q + R)`, solve the
Kermack–McKendrick SIR system with transmission rate `β`, removal rate `ρ + α` and population
`N`, so that `S' = -β S I / N` and `I' = β S I / N - (ρ + α) I`; the removed individuals split
into those in quarantine and those recovered, `Q' = α I - ρ Q` and `R' = ρ I + ρ Q`. All the laws
hold for all times `t ≥ 0`. The source uses this model when `N` is large and the quarantined
population stays small compared with `N` over the time interval considered. -/
structure IsSimplifiedSolution (N α β ρ : ℝ) (S I Q R : ℝ → ℝ) : Prop where
  /-- `(S, I, Q + R)` solves the Kermack–McKendrick SIR system with transmission rate `β`,
  removal rate `ρ + α` and population `N`. -/
  isSolution :
    MathlibExt.Biology.Epidemiology.SIR.IsSolution β (ρ + α) N S I fun t => Q t + R t
  /-- Quarantined individuals arrive at rate `α I` and recover at rate `ρ`. -/
  hasDerivAt_quarantined : ∀ t, 0 ≤ t → HasDerivAt Q (α * I t - ρ * Q t) t
  /-- Recovered individuals accumulate at rate `ρ I + ρ Q`. -/
  hasDerivAt_recovered : ∀ t, 0 ≤ t → HasDerivAt R (ρ * I t + ρ * Q t) t

/-- **The initial state of the Cauchy problem** (Hamelin, Iggidr, Rapaport, Sallet and Souza,
Section 3): `S(0) = N - ε`, `I(0) = ε`, `Q(0) = 0` and `R(0) = 0`. -/
def HasInitialState (N ε : ℝ) (S I Q R : ℝ → ℝ) : Prop :=
  S 0 = N - ε ∧ I 0 = ε ∧ Q 0 = 0 ∧ R 0 = 0

/-- **The observation** (Hamelin, Iggidr, Rapaport, Sallet and Souza, Section 3, equation (3)):
`y = (α I, Q)`, the flow of infected individuals placed in quarantine and the size of the
quarantined population. -/
def observation (α : ℝ) (I Q : ℝ → ℝ) : ℝ → ℝ × ℝ := fun t => (α * I t, Q t)

/-- A system of the kind Definition 1 of the source speaks about: a predicate saying that
`(S, I, Q, R)` is a trajectory of the system for the parameters `α`, `β`, `ρ`. `IsSolution N` and
`IsSimplifiedSolution N` are the two systems considered here. -/
abbrev Dynamics : Type := ℝ → ℝ → ℝ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop

/-- **The parameters are determined by the observation on `[0, t]`** (Hamelin, Iggidr, Rapaport,
Sallet and Souza, Section 3, Definition 1, first map): two admissible parameter triples whose
trajectories of `M` start at `(N - ε, ε, 0, 0)` and have the same observation on `[0, t]` are
equal. This is the injectivity on the admissible parameters of the map
`(α, β, ρ) ↦ y|_{[0,t]}`. -/
def IdentifiableOn (M : Dynamics) (N ε t : ℝ) : Prop :=
  ∀ α β ρ α' β' ρ' : ℝ, ∀ S I Q R S' I' Q' R' : ℝ → ℝ,
    IsAdmissible α β ρ → IsAdmissible α' β' ρ' →
    M α β ρ S I Q R → M α' β' ρ' S' I' Q' R' →
    HasInitialState N ε S I Q R → HasInitialState N ε S' I' Q' R' →
    EqOn (observation α I Q) (observation α' I' Q') (Icc 0 t) →
    α = α' ∧ β = β' ∧ ρ = ρ'

/-- **The parameters and the initial size are determined by the observation on `[0, t]`**
(Hamelin, Iggidr, Rapaport, Sallet and Souza, Section 3, Definition 1, second map): two admissible
parameter triples with initial sizes `ε, ε' ∈ (0, N)` whose trajectories of `M` start at
`(N - ε, ε, 0, 0)` and `(N - ε', ε', 0, 0)` and have the same observation on `[0, t]` are equal,
`ε` included. This is the injectivity of the map `(α, β, ρ, ε) ↦ y|_{[0,t]}` on the admissible
parameters and `(0, N)`. -/
def ObservableOn (M : Dynamics) (N t : ℝ) : Prop :=
  ∀ α β ρ ε α' β' ρ' ε' : ℝ, ∀ S I Q R S' I' Q' R' : ℝ → ℝ,
    IsAdmissible α β ρ → IsAdmissible α' β' ρ' → ε ∈ Ioo 0 N → ε' ∈ Ioo 0 N →
    M α β ρ S I Q R → M α' β' ρ' S' I' Q' R' →
    HasInitialState N ε S I Q R → HasInitialState N ε' S' I' Q' R' →
    EqOn (observation α I Q) (observation α' I' Q') (Icc 0 t) →
    α = α' ∧ β = β' ∧ ρ = ρ' ∧ ε = ε'

/-- **Identifiability** (Hamelin, Iggidr, Rapaport, Sallet and Souza, Section 3, Definition 1,
first part): for the population size `N` and the initial size `ε` of the infected population, the
system `M` is identifiable for the observation `y = (α I, Q)` if for some `t > 0` the observation
on `[0, t]` determines the admissible parameters `α`, `β`, `ρ`. `IdentifiableObservable M N` is
this and more, for one `t` and every `ε ∈ (0, N)`. -/
def Identifiable (M : Dynamics) (N ε : ℝ) : Prop :=
  ∃ t, 0 < t ∧ IdentifiableOn M N ε t

/-- **Identifiability and observability** (Hamelin, Iggidr, Rapaport, Sallet and Souza, Section 3,
Definition 1): for the population size `N`, the system `M` is identifiable and observable for the
observation `y = (α I, Q)` if for some `t > 0` the observation on `[0, t]` determines the
admissible parameters `α`, `β`, `ρ` for every initial size `ε ∈ (0, N)`, and moreover determines
`α`, `β`, `ρ` and `ε` together. -/
def IdentifiableObservable (M : Dynamics) (N : ℝ) : Prop :=
  ∃ t, 0 < t ∧ (∀ ε ∈ Ioo 0 N, IdentifiableOn M N ε t) ∧ ObservableOn M N t

/-- **Both SIR models with quarantine are identifiable and observable** (Hamelin, Iggidr,
Rapaport, Sallet and Souza, Section 4, Proposition 1 and Section 5, Proposition 2). For a
population of known size `N`, the model with quarantine-corrected mixing,

  `S' = -β S I / (N - Q)`,  `I' = β S I / (N - Q) - (ρ + α) I`,  `Q' = α I - ρ Q`,
  `R' = ρ I + ρ Q`

(`IsSolution`), and the simplified model, with the total population `N` in place of the mixing
population `N - Q` (`IsSimplifiedSolution`), both started from `(N - ε, ε, 0, 0)`, are
identifiable and observable for the observation `y = (α I, Q)` in the sense of Definition 1: each
of them has a time window `[0, t]` with `t > 0` on which the observation determines the admissible
parameters `α`, `β`, `ρ` (Assumption 1: positive, with `β / (ρ + α) > 1`) and the initial size
`ε ∈ (0, N)`.

The hypothesis `_hN : 0 < N` is the "Given `N > 0`" of the source's Definition 1. Lean does not
need it: for `N ≤ 0` the interval `(0, N)` is empty, so `IdentifiableObservable` holds for any
`t > 0`.

Source: F. Hamelin, A. Iggidr, A. Rapaport, G. Sallet and M. O. Souza, "Identifiability and
observability of the SIR model with quarantine", arXiv:2103.04614, Section 4, Proposition 1 and
Section 5, Proposition 2, with the systems (1) and (2), Assumption 1, the observation (3) and
Definition 1 of Sections 2 and 3. -/
public theorem_wanted identifiableObservable {N : ℝ} (_hN : 0 < N) :
    IdentifiableObservable (IsSolution N) N ∧
      IdentifiableObservable (IsSimplifiedSolution N) N

end WantedExt.Biology.Epidemiology.SIRQuarantineIdentifiabilityWanted
