/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import MathlibExt.Probability.MarkovChain.InhomogeneousPathSums

@[expose] public section

namespace MathlibExt.Economics.FrictionalLaborMarketWanted

open scoped BigOperators Topology

/-- A history of length `length + 1`, indexed in chronological order. -/
structure History (S : Type*) where
  length : ℕ
  state : Fin (length + 1) → S

def History.last {S : Type*} (h : History S) : S := h.state (Fin.last h.length)

def History.extend {S : Type*} (h : History S) (next : S) : History S :=
  ⟨h.length + 1, Fin.lastCases next h.state⟩

def History.singleton {S : Type*} (s : S) : History S := ⟨0, fun _ => s⟩

/-- On a set D, both g and the map taking u to the within-D Fréchet derivative of g at u
are differentiable over the reals; continuity of the second derivative is not required. -/
def twiceDifferentiableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (domain : Set E) : Prop :=
  DifferentiableOn ℝ g domain ∧
    DifferentiableOn ℝ (fun u => fderivWithin ℝ g domain u) domain

/-- Vacancies and employment are nonnegative; the third coordinate is real productivity. -/
def recruitmentDomain : Set (ℝ × ℝ × ℝ) :=
  {u | 0 ≤ u.1 ∧ 0 ≤ u.2.1}

/-- An environment consists of injective real labels of the finite idiosyncratic and aggregate
state spaces; nonnegative, normalised initial and transition laws for both; discount, income,
operating and entry costs, exit and separation bounds; and the production, recruitment and
mutually inverse matching functions subject to the bounds, regularity, shape and endpoint
assumptions in the
[planning problem](https://github.com/facebookresearch/atlas-lean/blob/f9d99453c2b23bd3989cb858be56af0ede7f4904/blueprint/roadmap/Economics/labor-and-distribution/efficient-firm-dynamics-under-competitive-search/planning-problem-with-firm-dynamics-and-search-frictions.md). -/
structure Environment (X Z : Type*) [Fintype X] [Fintype Z] where
  x : X → ℝ
  z : Z → ℝ
  x_injective : Function.Injective x
  z_injective : Function.Injective z
  β : ℝ
  b : ℝ
  f : ℝ
  δ₀ : ℝ
  s₀ : ℝ
  K : Z → ℝ
  F : ℝ → ℝ
  C : ℝ × ℝ × ℝ → ℝ
  matchingInverse : ℝ → ℝ
  matching : ℝ → ℝ
  π : X → X → ℝ
  ψ : Z → Z → ℝ
  π₀ : X → ℝ
  ψ₀ : Z → ℝ
  discount : β ∈ Set.Ioo 0 1
  unemploymentIncome : 0 ≤ b
  operatingCost : 0 ≤ f
  exitLowerBound : δ₀ ∈ Set.Ioc 0 1
  separationLowerBound : s₀ ∈ Set.Icc 0 1
  π_nonneg : ∀ x x', 0 ≤ π x x'
  π_sum : ∀ x, ∑ x', π x x' = 1
  ψ_nonneg : ∀ z z', 0 ≤ ψ z z'
  ψ_sum : ∀ z, ∑ z', ψ z z' = 1
  π₀_nonneg : ∀ x, 0 ≤ π₀ x
  π₀_sum : ∑ x, π₀ x = 1
  ψ₀_nonneg : ∀ z, 0 ≤ ψ₀ z
  ψ₀_sum : ∑ z, ψ₀ z = 1
  productionContinuous : ContinuousOn F (Set.Ici 0)
  productionIncreasing : StrictMonoOn F (Set.Ici 0)
  productionConcave : StrictConcaveOn ℝ (Set.Ici 0) F
  productionTwiceDifferentiable : twiceDifferentiableOn F (Set.Ioi 0)
  productionInadaZero : Filter.Tendsto (derivWithin F (Set.Ioi 0))
    (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop
  productionInadaInfinity : Filter.Tendsto (derivWithin F (Set.Ioi 0))
    Filter.atTop (𝓝 0)
  recruitmentTwiceDifferentiable : twiceDifferentiableOn C recruitmentDomain
  netIncreasingEmployment : ∀ x' z' V, 0 ≤ V →
    StrictMonoOn (fun L => x x' * z z' * F L - C (V, L, x x' * z z')) (Set.Ici 0)
  netIncreasingProductivity : ∀ V L, 0 ≤ V → 0 ≤ L →
    StrictMonoOn (fun p => p * F L - C (V, L, p))
      (Set.range fun q : X × Z => x q.1 * z q.2)
  netConcave : ∀ x' z', StrictConcaveOn ℝ (Set.Ici 0 ×ˢ Set.Ici 0)
    (fun u : ℝ × ℝ => x x' * z z' * F u.2 - C (u.1, u.2, x x' * z z'))
  matchingNonnegative : ∀ m ∈ Set.Ico 0 1, 0 ≤ matchingInverse m
  matchingRange : ∀ q, 0 ≤ q → matching q ∈ Set.Ico 0 1
  inverseMatching : ∀ m ∈ Set.Ico 0 1, matching (matchingInverse m) = m
  matchingInverseIdentity : ∀ q, 0 ≤ q → matchingInverse (matching q) = q
  matchingTwiceDifferentiable : twiceDifferentiableOn matchingInverse (Set.Ico 0 1)
  matchingIncreasing : StrictMonoOn matchingInverse (Set.Ico 0 1)
  matchingConvex : StrictConvexOn ℝ (Set.Ico 0 1) matchingInverse
  matchingZero : matchingInverse 0 = 0
  matchingSlopeZero : 1 ≤ derivWithin matchingInverse (Set.Ico 0 1) 0
  matchingInada : Filter.Tendsto (derivWithin matchingInverse (Set.Ico 0 1))
    (nhdsWithin 1 (Set.Iio 1)) Filter.atTop

/-- The tag separates initial incumbents from entrant cohorts. -/
structure FirmHistory (X : Type*) where
  incumbent : Bool
  history : History X

/-- A firm history of age a is active at date t exactly when a > t for an initial incumbent
or a ≤ t for an entrant cohort. -/
def active {X : Type*} (t : ℕ) (i : FirmHistory X) : Prop :=
  if i.incumbent then t < i.history.length else i.history.length ≤ t

def FirmHistory.extend {X : Type*} (i : FirmHistory X) (next : X) : FirmHistory X :=
  ⟨i.incumbent, i.history.extend next⟩

/-- A plan assigns real exit, separation, vacancy, matching, firm-mass and employment levels
to each pair of firm and aggregate histories, and a real entrant mass to each aggregate history
alone. The bounds and transition laws are imposed by feasibility. -/
structure Plan (X Z : Type*) where
  δ : FirmHistory X → History Z → ℝ
  s : FirmHistory X → History Z → ℝ
  V : FirmHistory X → History Z → ℝ
  m : FirmHistory X → History Z → ℝ
  N₀ : History Z → ℝ
  N : FirmHistory X → History Z → ℝ
  L : FirmHistory X → History Z → ℝ

/-- Initial data assign a nonnegative incumbent mass and nonnegative employment per incumbent
to each positive-age firm history and initial aggregate state. -/
structure InitialData (X Z : Type*) where
  N : {h : History X // 0 < h.length} → Z → ℝ
  L : {h : History X // 0 < h.length} → Z → ℝ
  massNonnegative : ∀ h z, 0 ≤ N h z
  employmentNonnegative : ∀ h z, 0 ≤ L h z

/-- For a type of mass N with employment L, vacancies V and matching probability m,
resource use is $N[L+\lambda(m)V]$, where $\lambda$ is inverse matching. -/
noncomputable def resourceUse {X Z : Type*} [Fintype X] [Fintype Z]
    (e : Environment X Z) (p : Plan X Z) (h : History Z) (i : FirmHistory X) : ℝ :=
  p.N i h * (p.L i h + e.matchingInverse (p.m i h) * p.V i h)

/-- Entry is nonnegative. At each active type, exit is in $[\delta_0,1]$, separation in
$[s_0,1]$, vacancies, mass and employment are nonnegative, and $0\le m<1$. Mass and employment
obey the two laws of motion and the entrant and initial-incumbent boundary conditions of the
[planning problem](https://github.com/facebookresearch/atlas-lean/blob/f9d99453c2b23bd3989cb858be56af0ede7f4904/blueprint/roadmap/Economics/labor-and-distribution/efficient-firm-dynamics-under-competitive-search/planning-problem-with-firm-dynamics-and-search-frictions.md).
At each aggregate history the sum of resource use over every finite set of active types is
at most one. -/
def feasible {X Z : Type*} [Fintype X] [Fintype Z]
    (e : Environment X Z) (initial : InitialData X Z) (p : Plan X Z) : Prop :=
  (∀ h, 0 ≤ p.N₀ h) ∧
  (∀ h i, active h.length i →
    p.δ i h ∈ Set.Icc e.δ₀ 1 ∧ p.s i h ∈ Set.Icc e.s₀ 1 ∧
    0 ≤ p.V i h ∧ p.m i h ∈ Set.Ico 0 1 ∧ 0 ≤ p.N i h ∧ 0 ≤ p.L i h) ∧
  (∀ h i, active h.length i → ∀ x' z',
    p.N (i.extend x') (h.extend z') =
      (1 - p.δ i h) * e.π i.history.last x' * p.N i h ∧
    p.L (i.extend x') (h.extend z') =
      (1 - p.s i h) * p.L i h + p.m i h * p.V i h) ∧
  (∀ h x',
    p.N ⟨false, History.singleton x'⟩ h = e.π₀ x' * p.N₀ h ∧
    p.L ⟨false, History.singleton x'⟩ h = 0) ∧
  (∀ (h : {h : History X // 0 < h.length}) z',
    p.N ⟨true, h.val⟩ (History.singleton z') = initial.N h z' ∧
    p.L ⟨true, h.val⟩ (History.singleton z') = initial.L h z') ∧
  (∀ h, ∀ types : Finset {i : FirmHistory X // active h.length i},
    (∑ i ∈ types, resourceUse e p h i.val) ≤ 1)

/-- The type's contribution is $N[xzF(L)-bL-f-C(V,L,xz)]$, where N is firm mass
and x and z are the final states' productivity labels. -/
noncomputable def firmSurplus {X Z : Type*} [Fintype X] [Fintype Z]
    (e : Environment X Z) (p : Plan X Z) (h : History Z) (i : FirmHistory X) : ℝ :=
  let productivity := e.x i.history.last * e.z h.last
  p.N i h * (productivity * e.F (p.L i h) - e.b * p.L i h - e.f -
    e.C (p.V i h, p.L i h, productivity))

/-- A plan has real value v if, at each aggregate history h, the active-type firm surpluses
have unconditional sum S(h), and the unconditional sum over histories of the discount factor
to the date times the history probability times $[S(h)-K(z)N_0(h)]$ equals v,
where z is the final aggregate state. -/
def hasValue {X Z : Type*} [Fintype X] [Fintype Z]
    (e : Environment X Z) (p : Plan X Z) (value : ℝ) : Prop :=
  ∃ surplus : History Z → ℝ,
    (∀ h, HasSum (fun i : {i : FirmHistory X // active h.length i} =>
      firmSurplus e p h i.val) (surplus h)) ∧
    HasSum (fun h : History Z => e.β ^ h.length *
      MathlibExt.Probability.InhomogeneousPathSums.pathWeight
        e.ψ₀ (fun _ => e.ψ) h.length h.state *
      (-e.K h.last * p.N₀ h + surplus h)) value

/-- This is the set of pairs (p,v) for which the plan p is feasible and has finite real value v. -/
def valuedFeasible {X Z : Type*} [Fintype X] [Fintype Z]
    (e : Environment X Z) (initial : InitialData X Z) : Set (Plan X Z × ℝ) :=
  {q | feasible e initial q.1 ∧ hasValue e q.1 q.2}

/-- **Planning problem for a frictional labor market with firm dynamics.**
Construct the set of feasible, valued plans maximizing discounted expected surplus for a
unit mass of infinitely lived, risk-neutral workers. Feasibility is required separately
from `IsMaxOn`; the set can be empty, and no optimizer's existence or uniqueness is asserted.

`Environment` records the discount, income, technology, costs, normalized finite-state
Markov laws, and matching assumptions. Real functions are extensions off their stated
domains. Twice differentiability means differentiability of the function and of its
within-domain Fréchet derivative; continuity of second derivatives is not required.
Recruitment regularity is on `V,L ≥ 0` and real productivity; net-output monotonicity
in productivity is on the realized products `x z`. Endpoint derivatives are one-sided.
The initial aggregate distribution `ψ₀` is supplied explicitly.

Histories have lengths `a + 1` and `t + 1`. At date zero, nonnegative mass and employment
are supplied conditional on the initial aggregate state for each incumbent history of
positive age; age-zero firms are entrants. At date `t`, initial incumbent ages satisfy
`a > t`, whereas entrant-cohort ages satisfy `a ≤ t`; age `a = t` is the cohort born at
date zero. Choices, masses, and employment depend on the tagged firm history and aggregate
history; entry depends only on the aggregate history. The conditional mass law contains
`π` but no aggregate transition factor `ψ`. History probabilities use the existing path
weight with the nonnegative, normalized initial and transition aggregate laws.

The resource constraint bounds every finite subsum by one. For signed surplus, this
statement adopts finite real unconditional sums, both within each history and over
discounted aggregate histories. Plans whose signed sums do not exist under this convention
are outside `valuedFeasible`; this is an explicit convergence convention of this formulation.
No nonsummable real `tsum` is used.

Source: L. Kaas and P. Kircher, "Efficient firm dynamics in a frictional labor market",
American Economic Review 105(10):3030–3060 (2015),
https://doi.org/10.1257/aer.20131702. Locators refer to the authors' peer-reviewed accepted
manuscript in the University of Edinburgh repository,
https://www.pure.ed.ac.uk/ws/files/19360210/Efficient_Firm_Dynamics.pdf:
Sections 2.1 and 2.3.1, equations (9)–(13), and footnote 10.
Here the endpoint conditions are one-sided limits and the matching probability ranges
over `[0,1)`. Equation (9) of the accepted manuscript includes the aggregate transition
probability; the displayed mass law here is conditional on the aggregate history and
omits that factor. -/
def_wanted frictionalLaborMarket_planningProblem
    (X Z : Type*) [Fintype X] [Fintype Z] [Nonempty X] [Nonempty Z]
    (e : Environment X Z) (initial : InitialData X Z) :
    {solutions : Set (Plan X Z × ℝ) // ∀ q, q ∈ solutions ↔
      q ∈ valuedFeasible e initial ∧ IsMaxOn Prod.snd (valuedFeasible e initial) q}

end MathlibExt.Economics.FrictionalLaborMarketWanted
