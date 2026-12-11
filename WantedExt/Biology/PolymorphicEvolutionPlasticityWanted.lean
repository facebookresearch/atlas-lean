/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.PolymorphicEvolutionPlasticity
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.EventJumpHold
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Order.LeftRightLim

/-!
# The polymorphic evolution sequence with phenotypic plasticity

For the population process use counts, not arbitrary real measures: divide by the positive
carrying capacity to observe atom masses. For the limit use the list of successive successful
mutant types as the countable state of the jump chain. Its observation is the equilibrium vector,
so two invasion histories may have the same observed state. Time indices below are nonnegative.
Equation and theorem numbers refer to arXiv:1708.01528.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter PhenotypicPlasticity
open MathlibExt.Probability.Process.EventJumpHold
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped NNReal Topology BigOperators

namespace PhenotypicPlasticity

variable {G P : Type*} [Fintype G] [Fintype P]

/-- In the environment `n` of a finite trait space, take the mutant `y`'s switching class and
freeze its effective death and switch rates there. Its extinction coordinate is the infimum of
the coordinates at `y` of the unit-cube zeros of the branching polynomial. At a nonnegative
resident equilibrium, this is the mutant branching extinction probability when the class is
closed under effective switching, as ensured by Assumptions 1–2. Without closure, the
restricted polynomial omits descendants that switch out of the class.

Sources: Baar and Bovier, §3.1, (3.8)–(3.10), https://doi.org/10.1214/18-EJP194. -/
def extinctionCoordinate (a : Rates G P) (n : G × P → ℝ) (y : G × P) : ℝ := by
  classical
  let s := residentTraits a {y}
  exact sInf {z : ℝ | ∃ v : s → ℝ, (∀ i, v i ∈ Set.Icc 0 1) ∧
    branchingPolynomial (fun i : s => a.birth i.val.2) (fun i => deathRate a n i.val.2)
      (fun i j => switchRate a n y.1 i.val.2 j.val.2) v = 0 ∧ ∃ i : s, i.val = y ∧ v i = z}

/-- For a resident equilibrium `n` and a mutant `y` outside its support, `w` is a post-invasion
attractor if it is nonnegative, zero off the enlarged switching closure `s`, and strictly stable
on `s` (some coordinates may vanish). In a neighborhood of the old equilibrium, every positive
initial condition in `s` flows towards `w`: every forward solution of the restricted ecological
ODE starting there tends to its restriction as time tends to infinity.

Sources: Baar and Bovier, Assumption 3, https://doi.org/10.1214/18-EJP194. -/
def IsInvasionAttractor (a : Rates G P) (n : G × P → ℝ) (y : G × P) (w : G × P → ℝ) : Prop := by
  classical
  let s := residentTraits a (insert y (Finset.univ.filter fun x => 0 < n x))
  let old : s → ℝ := fun i => n i
  let dest : s → ℝ := fun i => w i
  exact (∀ x, 0 ≤ w x) ∧ (∀ x ∉ s, w x = 0) ∧ StrictlyStable a s dest ∧
    ∃ U ∈ 𝓝 old, ∀ z : ℝ → (s → ℝ), z 0 ∈ U → (∀ i, 0 < z 0 i) →
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt z (restrictedField a s (z t)) (Set.Ici 0) t) →
      Tendsto z atTop (𝓝 dest)

/-- At each genotype, if the natural switching rate along a directed edge vanishes then every
induced switching coefficient along that edge vanishes, regardless of the inducing phenotype.
Thus zero versus positive switching does not depend on the nonnegative population environment.

Sources: Baar and Bovier, Assumption 1, https://doi.org/10.1214/18-EJP194. -/
def EnvironmentIndependentEdges (a : Rates G P) : Prop :=
  ∀ g p q, a.natural g p q = 0 → ∀ h, a.induced g p q h = 0

/-- Starting at the ambient resident equilibrium `n`, read a finite history of successful mutant
traits from oldest to newest (the newest is at the head). Each invader moves to the unique
attractor in the enlarged system. The recursion keeps the old vector if no unique attractor
exists; the invasion hypothesis supplies uniqueness at a possible successful invasion.

Sources: Baar and Bovier, Assumption 3 and (3.12), https://doi.org/10.1214/18-EJP194. -/
def equilibriumAfter (a : Rates G P) (n : G × P → ℝ) : List (G × P) → (G × P → ℝ)
  | [] => n
  | y :: hist => by
    classical
    let old := equilibriumAfter a n hist
    exact if h : ∃! w, IsInvasionAttractor a old y w then h.exists.choose else old

/-- At a nonnegative resident equilibrium `n` on finite traits, the event in which parent `x`
produces a successful invading type `y` has rate `m(x₁) b(x₂) n(x) (1−q(y)) M(x,y)`; no change
of equilibrium is counted when `y` is already resident. Off physical states negative expressions
are truncated to zero so this is a nonnegative rate everywhere.

Sources: Baar and Bovier, Theorem 3.3, (3.12)–(3.13), https://doi.org/10.1214/18-EJP194. -/
def invasionRate (a : Rates G P) (n : G × P → ℝ) (x y : G × P) : ℝ≥0 :=
  if 0 < n y then 0 else Real.toNNReal
    ((a.mutation x.1 : ℝ) * a.birth x.2 * n x * (1 - extinctionCoordinate a n y) * a.kernel x y)

/-- On finite traits, switching edges are environment-independent, all directed paths of
positive natural switches have return paths at the same genotype, and every positive-rate
invasion from a reachable resident state has a unique stable attracting equilibrium. Reachable
means obtainable from any initially coexisting community by zero or more positive-rate
invasions followed by ecological attraction. No minimum number of survivors is imposed on
intermediate states: in particular the next invasion from a singleton needs an attractor too.

Sources: Baar and Bovier, Assumptions 1–3 and the iteration of (3.12)–(3.13) in Theorem 3.3,
https://doi.org/10.1214/18-EJP194. The invasion hypothesis is explicitly imposed at every
reachable equilibrium for the iterated process. -/
def EvolutionHypotheses (a : Rates G P) : Prop :=
  EnvironmentIndependentEdges a ∧
  (∀ g p q, Relation.ReflTransGen (fun i j => 0 < a.natural g i j) p q →
    Relation.ReflTransGen (fun i j => 0 < a.natural g i j) q p) ∧
  ∀ r n, Coexist a r n → ∀ old, Relation.ReflTransGen
    (fun u w => ∃ x y, 0 < invasionRate a u x y ∧ IsInvasionAttractor a u y w) n old →
    ∀ x y, 0 < invasionRate a old x y → ∃! w, IsInvasionAttractor a old y w

/-- Four microscopic event labels: a clonal birth at `x`, a mutant birth from `x` to `y`, a death
at `x`, or a phenotype switch from `x` to `p` with genotype unchanged.

Sources: Baar and Bovier, §2, (2.3), https://doi.org/10.1214/18-EJP194. -/
abbrev PopulationEvent (G P : Type*) :=
  (G × P) ⊕ (((G × P) × (G × P)) ⊕ ((G × P) ⊕ ((G × P) × P)))

/-- For each microscopic event give its source trait, its rate per individual at that source,
and its signed count increment. With nonnegative densities `n` and mutation scale `u ∈ [0,1]`,
a clonal birth at `x` has rate `b(x₂)(1−u m(x₁))`, a mutant birth of `y` has rate
`b(x₂) u m(x₁) M(x,y)`, death has the effective death rate, and a switch has the effective
switch rate. The respective increments are `δₓ`, `δᵧ`, `−δₓ`, and `δ_(x₁,q)−δₓ`.

Sources: Baar and Bovier, §2, (2.3)–(2.4), https://doi.org/10.1214/18-EJP194. -/
def eventProfile (a : Rates G P) (u : ℝ≥0) (n : G × P → ℝ) :
    PopulationEvent G P → (G × P) × ℝ≥0 × (G × P → ℤ) := by
  classical
  exact fun e => match e with
    | .inl x => (x, a.birth x.2 * (1 - u * a.mutation x.1), Pi.single x 1)
    | .inr (.inl (x, y)) => (x, a.birth x.2 * u * a.mutation x.1 * a.kernel x y, Pi.single y 1)
    | .inr (.inr (.inl x)) => (x, (deathRate a n x.2).toNNReal, -Pi.single x 1)
    | .inr (.inr (.inr (x, q))) =>
      (x, (switchRate a n x.1 x.2 q).toNNReal, Pi.single (x.1, q) 1 - Pi.single x 1)

/-- In the finite microscopic model with capacity `K > 0`, mutation scale `u ∈ [0,1]` and counts
`N`, multiply the event's per-individual rate at density `N/K` by the size of its source
population and add its signed increment to `N`. A negative count at an impossible, zero-rate
successor is set to zero.

Sources: Baar and Bovier, §2, (2.3), https://doi.org/10.1214/18-EJP194. -/
def populationEvent (a : Rates G P) (K : ℕ) (u : ℝ≥0) (N : G × P → ℕ) (e : PopulationEvent G P) :
    ℝ≥0 × (G × P → ℕ) :=
  let (x, h, δ) := eventProfile a u (fun y => (N y : ℝ) / K) e
  (N x * h, fun y => ((N y : ℤ) + δ y).toNat)

/-- In a finite event model with nonnegative rates and given successors on a measurable state
space, the driving law draws independent unit exponential clocks and random transition maps.
At a state of positive total rate these choose events proportionally to their rates; at zero
total rate the state stays put. Events with the same successor add their weights.

Sources: Baar and Bovier, §2 (2.3) and §3 (3.13); jump–hold construction as in J. R. Norris,
*Markov Chains*, §2.6. https://doi.org/10.1214/18-EJP194. -/
def eventInput {E S : Type*} [Fintype E] [MeasurableSpace S] (step : S → E → ℝ≥0 × S) :
    Measure (ℕ → (S → S) × ℝ) :=
  JumpHold.inputMeasure (jumpPMF (fun e x => (step x e).1) (fun e x => (step x e).2)
    (fun e x => (step x e).1.coe_nonneg))

/-- For a finite event model with nonnegative rates, start in `s` and run the jump–hold path:
unit exponential clocks are divided by the sum of the event rates, and the sampled transition
map selects the successor. Zero total rate uses a fictitious unit-rate self transition. The
underlying path construction returns its initial state past a finite explosion time.

Sources: Baar and Bovier, §2 (2.3) and §3 (3.13); jump–hold construction as in J. R. Norris,
*Markov Chains*, §2.6. https://doi.org/10.1214/18-EJP194. -/
def eventPath {E S : Type*} [Fintype E] (step : S → E → ℝ≥0 × S) (s : S)
    (ω : ℕ → (S → S) × ℝ) (t : ℝ) : S :=
  JumpHold.path (holdRate fun e x => (step x e).1) s ω t

private instance {E S : Type*} [Fintype E] [MeasurableSpace S] (step : S → E → ℝ≥0 × S) :
    IsProbabilityMeasure (eventInput step) := by unfold eventInput; infer_instance

/-- With initial equilibrium `n` on finite traits, the event indexed by `(parent, mutant)` at
history `h` has the invasion rate at the equilibrium reached after `h`; its successor prepends
the mutant. Zero-rate events do not occur. Observing `equilibriumAfter` maps this event chain
on a countable space back to the equilibrium density vectors.

Sources: Baar and Bovier, Theorem 3.3, (3.12)–(3.13), https://doi.org/10.1214/18-EJP194. -/
def evolutionEvent (a : Rates G P) (n : G × P → ℝ) (h : List (G × P))
    (e : (G × P) × (G × P)) : ℝ≥0 × List (G × P) :=
  (invasionRate a (equilibriumAfter a n h) e.1 e.2, e.2 :: h)

-- Histories form a countable discrete state space; the indices of density vectors need no
-- separately supplied measurable structure.
local instance {X : Type*} : MeasurableSpace (List X) := ⊤

/-- With unit mutation scale, the ecological field loses the mutant fraction of births from each
parental type and receives mutant newborns from all possible parents according to the kernel.
The finite-dimensional polynomial is evaluated at real vectors; densities are nonnegative.

Sources: Baar and Bovier, Theorem 2.1, (2.6), https://doi.org/10.1214/18-EJP194. -/
def mutationField (a : Rates G P) (n : G × P → ℝ) (x : G × P) : ℝ :=
  ecologicalField a n x - n x * a.mutation x.1 * a.birth x.2 +
    ∑ y, n y * a.mutation y.1 * a.birth y.2 * a.kernel y x

/-- The shared birth, death and switching noises on a probability space: one measurable random
measure for each event label, with intensity `dt × counting × dθ` on nonnegative times and
thresholds. Counts on finite-intensity measurable sets have the corresponding Poisson law;
counts on disjoint sets are jointly independent. The event measures are mutually independent
and their whole family is independent of the entire initial-count sequence `N`. Splitting the
mutation and switch target marks into separate labels gives the paper's counting mark law.
There is no capacity index on the noises.

Sources: Baar and Bovier, §2.1(i)–(v), https://doi.org/10.1214/18-EJP194. -/
def SharedPopulationNoise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : ℕ → Ω → G × P → ℕ) (η : PopulationEvent G P → Ω → Measure (ℝ × ℕ × ℝ)) : Prop :=
  let dt := (volume : Measure ℝ).restrict (Set.Ici 0)
  let ν := dt.prod ((Measure.count : Measure ℕ).prod dt)
  (∀ e, Measurable (η e)) ∧ ProbabilityTheory.iIndepFun η μ ∧
    ProbabilityTheory.IndepFun (fun ω k => N k ω) (fun ω e => η e ω) μ ∧
    (∀ e B, MeasurableSet B → ν B ≠ ⊤ → ProbabilityTheory.HasLaw (fun ω => η e ω B)
      ((ProbabilityTheory.poissonMeasure (ν B).toNNReal).map (fun m : ℕ => (m : ENNReal))) μ) ∧
    ∀ e (l : ℕ) (B : Fin l → Set (ℝ × ℕ × ℝ)), (∀ i, MeasurableSet (B i)) →
      Pairwise (fun i j => Disjoint (B i) (B j)) →
      ProbabilityTheory.iIndepFun (fun i ω => η e ω (B i)) μ

/-- With unit mutation scale and capacity `K > 0`, the count path `c` is right-continuous with
left limits on nonnegative time. Its count at `t` equals its initial count plus the signed
event increments integrated against the point measures on `(0,t]`. A mark `(s,i,θ)` is used
only if the zero-based label `i` is below the source count just before `s` and `θ` is between
zero and the per-individual rate evaluated at `c(s−)/K`.

Sources: Baar and Bovier, §2.1, equation (2.4), https://doi.org/10.1214/18-EJP194. -/
def DrivenCounts (a : Rates G P) (K : ℕ) (N : G × P → ℕ)
    (η : PopulationEvent G P → Measure (ℝ × ℕ × ℝ)) (c : ℝ → G × P → ℕ) : Prop :=
  (∀ t ≥ (0 : ℝ), ContinuousWithinAt c (Set.Ici t) t) ∧
    (∀ t > (0 : ℝ), ∃ v, Tendsto c (𝓝[<] t) (𝓝 v)) ∧ c 0 = N ∧
    ∀ t ≥ (0 : ℝ), ∀ x, (c t x : ℝ) = N x + ∑ e, ∫ m : ℝ × ℕ × ℝ,
      let pre := Function.leftLim c m.1
      let (p, h, δ) := eventProfile a 1 (fun y => (pre y : ℝ) / K) e
      if m.1 ∈ Set.Ioc 0 t ∧ m.2.1 < pre p ∧ m.2.2 ∈ Set.Icc 0 (h : ℝ) then (δ x : ℝ)
      else 0 ∂(η e)

/-- **Fixed-time large-population limit.** On a finite trait space assume a vanishing natural
switch rate has zero induction at every phenotype. Take unit mutation scale, capacities
`K = k+1`, and measurable initial counts whose densities converge almost surely to a
deterministic nonnegative vector `v`. On one probability space use the same independent
Poisson event measures at every capacity, independent of the entire sequence of initial counts.
The count paths are measurable at every time and solve the thinned point-measure equation (2.4)
almost surely. For every `T > 0` there is a continuous nonnegative solution of (2.6) on `[0,T]`
starting at `v`, unique there, and the density paths converge to it almost surely uniformly in
total variation (the sum of the absolute differences of finite atom masses).

Sources: Baar and Bovier, Assumption 1, §2.1 and Theorem 2.1, (2.4)–(2.6),
https://doi.org/10.1214/18-EJP194; arXiv:1708.01528, §2. -/
theorem_wanted populationLawOfLargeNumbers (a : Rates G P) (hedges : EnvironmentIndependentEdges a)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ → Ω → G × P → ℕ) (hN : ∀ k, Measurable (N k))
    (η : PopulationEvent G P → Ω → Measure (ℝ × ℕ × ℝ)) (hlaw : SharedPopulationNoise μ N η)
    (C : ℕ → Ω → ℝ → G × P → ℕ) (hmeas : ∀ k t, Measurable (fun ω => C k ω t))
    (hpath : ∀ᵐ ω ∂μ, ∀ k, DrivenCounts a (k + 1) (N k ω) (fun e => η e ω) (C k ω))
    (v : G × P → ℝ) (hv : ∀ x, 0 ≤ v x)
    (hinit : ∀ᵐ ω ∂μ, Tendsto (fun k x => (N k ω x : ℝ) / (k + 1 : ℕ)) atTop (𝓝 v))
    (T : ℝ) (hT : 0 < T) :
    let I := Set.Icc 0 T
    let solves := fun z : ℝ → (G × P → ℝ) => z 0 = v ∧
      ∀ t ∈ I, HasDerivWithinAt z (mutationField a (z t)) I t
    ∃ z, solves z ∧ ContinuousOn z I ∧ (∀ t ∈ I, ∀ x, 0 ≤ z t x) ∧
      (∀ w, solves w → Set.EqOn w z I) ∧ ∀ᵐ ω ∂μ, ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
        ∀ t ∈ I, ∑ x, |(C k ω t x : ℝ) / (k + 1 : ℕ) - z t x| < ε

/-- **Polymorphic evolution sequence with phenotypic plasticity.** On finite discrete genotype
and phenotype sets suppose switching edges are environment-independent, all switching classes
are recurrent, and each positive-rate invasion from every reachable equilibrium, including a
singleton, has a unique locally strictly stable attracting equilibrium. Start with coexisting
residents at `n`; at each
positive capacity the random counts have exactly their switching closure as support and their
rescaled vectors tend almost surely to `n`. Mutation probabilities have scale `u(K) ∈ [0,1]`,
eventually positive, with `exp(−VK)/u(K) → 0` for every `V > 0` and `K log(K) u(K) → 0`.
At any finite family of nonnegative times, the laws of the microscopic density vectors at
times `t/(K u(K))` converge weakly to those of the pure jump process started at `n` with
post-invasion equilibria and parent–mutant rates (3.12)–(3.13). The microscopic jump noise
is independent of the initial counts. The sequence indexes positive capacities by `K = k+1`.

Sources: M. Baar and A. Bovier, *The polymorphic evolution sequence for populations with
phenotypic plasticity*, Theorem 3.3, https://doi.org/10.1214/18-EJP194;
arXiv:1708.01528, Assumptions 1–3 and (3.9)–(3.13). -/
theorem_wanted polymorphicEvolutionSequence_finiteDimensional
    (a : Rates G P) (r : Finset (G × P)) (n : G × P → ℝ)
    (hmodel : EvolutionHypotheses a) (hres : Coexist a r n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ → Ω → G × P → ℕ) (hN : ∀ k, Measurable (N k))
    (hsupp : ∀ k, ∀ᵐ ω ∂μ, ∀ x, 0 < N k ω x ↔ x ∈ residentTraits a r)
    (hinit : ∀ᵐ ω ∂μ, Tendsto (fun k x => (N k ω x : ℝ) / (k + 1 : ℕ)) atTop (𝓝 n))
    (u : ℕ → ℝ≥0) (hu : ∀ k, u k ≤ 1) (hpos : ∀ᶠ k in atTop, 0 < u k)
    (hslow : ∀ V : ℝ, 0 < V → Tendsto (fun k : ℕ =>
      Real.exp (-V * (k + 1 : ℕ)) / (u k : ℝ)) atTop (𝓝 0))
    (hfast : Tendsto (fun k : ℕ => (k + 1 : ℝ) * Real.log (k + 1 : ℝ) * u k) atTop (𝓝 0))
    (m : ℕ) (t : Fin m → ℝ≥0) :
    TendstoInDistribution (fun k (ω : Ω × (ℕ → ((G × P → ℕ) → (G × P → ℕ)) × ℝ)) i x =>
      (eventPath (populationEvent a (k+1) (u k)) (N k ω.1) ω.2
        ((t i : ℝ) / ((k + 1 : ℕ) * (u k : ℝ))) x : ℝ) / (k + 1 : ℕ)) atTop
      (fun ω i => equilibriumAfter a n (eventPath (evolutionEvent a n) [] ω (t i)))
      (fun k => μ.prod (eventInput (populationEvent a (k+1) (u k))))
      (eventInput (evolutionEvent a n))

end PhenotypicPlasticity
