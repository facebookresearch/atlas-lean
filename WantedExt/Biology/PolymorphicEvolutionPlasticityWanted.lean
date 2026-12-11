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
the coordinates at `y` of the unit-cube zeros of the branching polynomial. For a resident
equilibrium these are the coordinates of the least zero, i.e. the branching extinction vector.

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

/-- For a model on finite traits, the three switching and invasion assumptions: zero natural
rates have zero induction at every inducing phenotype; for each genotype every directed path
of positive natural switches has a return path (all classes in the finite chain are recurrent);
and for any coexisting residents every possible mutant outside their support with positive
branching survival has a unique stable attracting equilibrium of the enlarged system.

Sources: Baar and Bovier, Assumptions 1–3 and the sentence following Assumption 3,
https://doi.org/10.1214/18-EJP194. -/
def EvolutionHypotheses (a : Rates G P) : Prop :=
  (∀ g p q, a.natural g p q = 0 → ∀ h, a.induced g p q h = 0) ∧
  (∀ g p q, Relation.ReflTransGen (fun i j => 0 < a.natural g i j) p q →
    Relation.ReflTransGen (fun i j => 0 < a.natural g i j) q p) ∧
  ∀ r n, Coexist a r n → ∀ y ∉ residentTraits a r,
    (∃ x ∈ residentTraits a r, 0 < a.mutation x.1 * a.kernel x y) →
    0 < 1 - extinctionCoordinate a n y → ∃! w, IsInvasionAttractor a n y w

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

/-- Four microscopic event labels: a clonal birth at `x`, a mutant birth from `x` to `y`, a death
at `x`, or a phenotype switch from `x` to `p` with genotype unchanged.

Sources: Baar and Bovier, §2, (2.3), https://doi.org/10.1214/18-EJP194. -/
abbrev PopulationEvent (G P : Type*) :=
  (G × P) ⊕ (((G × P) × (G × P)) ⊕ ((G × P) ⊕ ((G × P) × P)))

/-- In the finite microscopic model with capacity `K > 0`, mutation scale `u ∈ [0,1]` and counts
`N`, the event gives its rate and successor. Multiply the parent count by the clonal or mutant
birth rate, the effective death rate or the switch rate; evaluate competition and induction at
`N/K`. Birth adds one newborn, death removes one individual, and switching moves one individual
without changing genotype. At an empty source the rate is zero; truncated natural subtraction
also defines its unused successor. The formula uses nonnegative subtraction for `1−u m(g)`.

Sources: Baar and Bovier, §2, (2.3), https://doi.org/10.1214/18-EJP194. -/
def populationEvent (a : Rates G P) (K : ℕ) (u : ℝ≥0) (N : G × P → ℕ) :
    PopulationEvent G P → ℝ≥0 × (G × P → ℕ) := by
  classical
  let n : G × P → ℝ := fun x => (N x : ℝ) / K
  exact fun e => match e with
    | .inl x => (N x * a.birth x.2 * (1 - u * a.mutation x.1), N + Pi.single x 1)
    | .inr (.inl (x, y)) =>
      (N x * a.birth x.2 * u * a.mutation x.1 * a.kernel x y, N + Pi.single y 1)
    | .inr (.inr (.inl x)) => (N x * (deathRate a n x.2).toNNReal, N - Pi.single x 1)
    | .inr (.inr (.inr (x, q))) =>
      (N x * (switchRate a n x.1 x.2 q).toNNReal, N - Pi.single x 1 + Pi.single (x.1, q) 1)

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

/-- **Fixed-time large-population limit.** On a finite trait space take unit mutation scale,
positive capacities `K = k+1` and random initial counts and jump inputs on a probability space.
For each capacity the inputs have the microscopic jump law independently of the initial counts.
Suppose the initial densities converge almost surely to a deterministic nonnegative vector `v`.
For every `T > 0` there is a continuous nonnegative solution of (2.6) on `[0,T]` starting at `v`,
unique there, and the density paths converge to it almost surely uniformly in total variation
(the sum of the absolute differences of finite atom masses).

Sources: Baar and Bovier, Theorem 2.1, (2.5)–(2.6), https://doi.org/10.1214/18-EJP194;
arXiv:1708.01528, §2. -/
theorem_wanted populationLawOfLargeNumbers (a : Rates G P)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ → Ω → G × P → ℕ) (noise : ℕ → Ω → ℕ → ((G × P → ℕ) → (G × P → ℕ)) × ℝ)
    (hmeas : ∀ k, Measurable (fun ω => (N k ω, noise k ω)))
    (hlaw : ∀ k, μ.map (fun ω => (N k ω, noise k ω)) =
      (μ.map (N k)).prod (eventInput (populationEvent a (k + 1) 1)))
    (v : G × P → ℝ) (hv : ∀ x, 0 ≤ v x)
    (hinit : ∀ᵐ ω ∂μ, Tendsto (fun k x => (N k ω x : ℝ) / (k + 1 : ℕ)) atTop (𝓝 v))
    (T : ℝ) (hT : 0 < T) :
    let I := Set.Icc 0 T
    let solves := fun z : ℝ → (G × P → ℝ) => z 0 = v ∧
      ∀ t ∈ I, HasDerivWithinAt z (mutationField a (z t)) I t
    ∃ z, solves z ∧ ContinuousOn z I ∧ (∀ t ∈ I, ∀ x, 0 ≤ z t x) ∧
      (∀ w, solves w → Set.EqOn w z I) ∧ ∀ᵐ ω ∂μ, ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
        ∀ t ∈ I, ∑ x, |(eventPath (populationEvent a (k + 1) 1) (N k ω) (noise k ω) t x : ℝ) /
          (k + 1 : ℕ) - z t x| < ε

/-- **Polymorphic evolution sequence with phenotypic plasticity.** On finite discrete genotype
and phenotype sets suppose switching edges are environment-independent, all switching classes
are recurrent, and each possible surviving invasion from coexisting residents has a unique
locally strictly stable attracting equilibrium. Start with coexisting residents at `n`; at each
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
