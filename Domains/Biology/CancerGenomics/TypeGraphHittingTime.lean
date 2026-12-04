/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.EventJumpHold
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Path weights and the target hitting time on a type graph

Nicholson and Antal model the emergence of a cell type in a growing population by a
continuous-time multitype branching process spreading through a finite directed acyclic graph
`G` of cell types, from a root type to a target type. A type-`x` cell divides at rate `α(x)`,
dies at rate `β(x)` and, for each edge `x → y` of `G`, produces an extra type-`y` cell at rate
`ν(x, y)`; cells act independently. The fitness of type `x` is `λ(x) = α(x) - β(x)`, and
`α`, `β`, `λ` without argument are the root's parameters. The source's vertices are `1, …, N`
with root `1` and target `N`; here they form any finite type `V` with a root and a target
(`Model`).

The process is the jump-chain/holding-time chain on population vectors `V → ℕ` built by
`EventJumpHold` from the event rates (`Model.eventRate`, `eventSucc`), started from `z` root
cells (`Model.population`). The target hitting time is
`T = inf {t ≥ 0 | Z_N(t) > 0}` in `ℝ≥0∞` (`Model.hittingTime`).

For a root-to-target path `p = (p₁ = 1, p₂, …, p_{l+1} = N)` the path weight is
`w(p) = ν(p₁, p₂) ∏_{i=2}^{l} ν(p_i, p_{i+1}) / (λ - λ(p_i))` (`Model.pathWeight`), the total
weight of a vertex `x` is `φ_x = ∑_{p ∈ P_{1,x}} w(p)` (`Model.totalWeight`), the growth
amplitude is `Φ_x = φ_x / (λ - λ(x))` with `Φ_1 = 1` (`Model.growthAmplitude`) and the time
centring is `μ = (1/λ) log (λ² / (α φ_N))` (`Model.centring`). The right-hand side of
equation (4), `((λ/α) / (1 + e^{λ t}) + β/α)^z`, is `hittingLimit`.

## Main results

* `Model.totalWeight_eq_sum_parents`: in an acyclic type graph, for every vertex `y` other than
  the root, `φ_y = ∑_{x → y} Φ_x ν(x, y)`, the sum over the parents `x` of `y`.
* `Model.growthAmplitude_pathModel`, `Model.totalWeight_pathModel_target`: on the path graph
  `0 → 1 → ⋯ → n + 1` with division rates `a`, death rates `b` and edge rates `u`,
  `Φ_k = ∏_{j < k} u_j / (λ - λ_{j+1})` for every vertex `k` and
  `φ_{n+1} = u_0 ∏_{j < n} u_{j+1} / (λ - λ_{j+1})`, where `λ_j = a_j - b_j` and `λ = λ_0`.
* `Model.centring_pathModel`: on that path graph, if `λ > 0`, `u_j > 0` for `j ≤ n` and
  `λ_j < λ` for `1 ≤ j ≤ n`, then
  `μ = (1/λ) log (λ² / (a_0 u_0)) + (1/λ) ∑_{j < n} log ((λ - λ_{j+1}) / u_{j+1})`.
* `hittingLimit_antitone`, `continuous_hittingLimit`, `tendsto_hittingLimit_atBot`,
  `tendsto_hittingLimit_atTop`: for root rates `0 ≤ β < α`, the function
  `t ↦ ((λ/α)/(1 + e^{λ t}) + β/α)^z` of equation (4) is continuous and antitone, tends to `1`
  as `t → -∞` and to `(β/α)^z` as `t → ∞`.
* `Model.approxSurvival_eq_hittingLimit`: if `λ > 0` and `φ_N > 0`, the approximation
  `((λ/α)/(1 + e^{λ t} φ_N α / λ²) + β/α)^z` of equation (5) equals the function of
  equation (4) at `t - μ`.
* `Model.approxSurvival_centring_eq_half`: if `λ > 0`, `φ_N > 0`, `β = 0` and `z = 1`, the
  approximation of equation (5) takes the value `1/2` at `t = μ`.
* `Model.totalWeight_withSeeding_target`, `Model.tendsto_centring_withSeeding`: in an acyclic
  type graph whose root is not the target, replacing the target seeding rates `ν(x, N)` by
  `s(x)` gives `φ_N = ∑_{x → N} Φ_x s(x)`, and along seeding rates `s_k → 0` with `λ > 0` and
  `φ_N > 0` for every `k`, the centring `μ` tends to `∞`.
* `isProbabilityMeasure_binomialErlangMeasure`: for `0 ≤ p ≤ 1` and `r > 0`, the mixture of
  Erlang laws of rate `r` with binomial shape is a probability measure.

The almost sure growth of the non-target types (Theorem 3 of the source) and the limit law of
the centred hitting time as the target seeding rates tend to `0` (Theorem 1) are stated in
`WantedExt.Biology.CancerGenomics.TypeGraphHittingTimeWanted`.

## References

* M. D. Nicholson, T. Antal, "Competing evolutionary paths in growing populations with
  applications to multidrug resistance", *PLoS Computational Biology* 15(4) (2019) e1006866,
  General framework (equations (1)–(3)), Theorem 1 with equations (4)–(9), and Materials and
  methods, Theorem 3, <https://doi.org/10.1371/journal.pcbi.1006866>, PMCID PMC6483269.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process

open scoped NNReal ENNReal

namespace Domains.Biology.CancerGenomics.TypeGraphHittingTime

@[expose] public section

noncomputable section

/-- **Branching process on a type graph.** The data of the source's general framework: a type
graph `graph` (an edge `x → y` lets a type-`x` cell produce a type-`y` cell), a root type `root`
(the source's vertex `1`), a target type `target` (the source's vertex `N`), division rates
`birth x = α(x)`, death rates `death x = β(x)` and transition rates `trans x y = ν(x, y)`, all
per cell and per unit time.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (the cell-level dynamics and the graph `G = (V, E)`). -/
structure Model (V : Type*) where
  /-- The type graph `G`. -/
  graph : Digraph V
  /-- The root type, where the population starts. -/
  root : V
  /-- The target type. -/
  target : V
  /-- The division rate `α(x)` of a type-`x` cell. -/
  birth : V → ℝ≥0
  /-- The death rate `β(x)` of a type-`x` cell. -/
  death : V → ℝ≥0
  /-- The transition rate `ν(x, y)` along an edge `x → y`. -/
  trans : V → V → ℝ≥0

/-- **Events of the type-graph process.** `Sum.inl x` is the division of a type-`x` cell,
`Sum.inr (Sum.inl x)` the death of a type-`x` cell and `Sum.inr (Sum.inr (x, y))` the
production of a type-`y` cell by a type-`x` cell.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (the three cell-level reactions). -/
abbrev Event (V : Type*) := V ⊕ V ⊕ (V × V)

/-- **Successor of an event.** The population vector after an event at population `n`: a
division of a type-`x` cell adds one type-`x` cell, a death of a type-`x` cell removes one
(truncated subtraction, so a type with no cell keeps `0`), and a type-`x` cell producing a
type-`y` cell adds one type-`y` cell and keeps the type-`x` cell.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (`(x) → (x), (x)`, `(x) → ∅`, `(x) → (x), (y)`). -/
def eventSucc {V : Type*} [DecidableEq V] (e : Event V) (n : V → ℕ) : V → ℕ :=
  match e with
  | Sum.inl x => Function.update n x (n x + 1)
  | Sum.inr (Sum.inl x) => Function.update n x (n x - 1)
  | Sum.inr (Sum.inr (_, y)) => Function.update n y (n y + 1)

/-- **Hitting-time limit function.** For root division rate `a = α`, root death rate
`b = β`, `z` initial root cells and a time `t`, the value
`((λ/α) / (1 + e^{λ t}) + β/α)^z` with `λ = α - β`. For `α = 0` the Lean value uses
`x / 0 = 0`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Theorem 1, equation (4) (right-hand side). -/
def hittingLimit (a b : ℝ) (z : ℕ) (t : ℝ) : ℝ :=
  ((a - b) / a / (1 + Real.exp ((a - b) * t)) + b / a) ^ z

/-- **Erlang law.** For `k ∈ ℕ` and a rate `r`, the law of the sum of `k` independent
exponential random variables of rate `r`: the image of the product of `k` copies of
`expMeasure r` under `x ↦ ∑ i, x i`. For `k = 0` it is the image of the one-point product
measure under the zero map.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Materials and methods, Theorem 3 (`W` is a sum of independent exponential variables). -/
def erlangMeasure (k : ℕ) (r : ℝ) : Measure ℝ :=
  (Measure.pi fun _ : Fin k => expMeasure r).map fun x => ∑ i, x i

/-- **Binomial–Erlang mixture.** For `z ∈ ℕ`, a success probability `p` and a rate `r`, the
mixture `∑_{k=0}^{z} C(z, k) p^k (1 - p)^{z-k} · erlangMeasure k r` of Erlang laws with binomial
weights. Each weight enters through `ENNReal.ofReal`, so a negative weight counts as `0`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Materials and methods, Theorem 3 (`W` is a sum of `K` independent exponential variables with
parameter `λ/α`, where `K` is binomial with `z` trials and success probability `λ/α`). -/
def binomialErlangMeasure (z : ℕ) (p r : ℝ) : Measure ℝ :=
  ∑ k ∈ range (z + 1),
    ENNReal.ofReal ((z.choose k : ℝ) * p ^ k * (1 - p) ^ (z - k)) • erlangMeasure k r

/-- **Paths between two vertices.** For a digraph `G` on a finite type and vertices `a`, `b`,
the finite set of duplicate-free vertex lists `p = (p₁, …, p_{l+1})` with `p₁ = a`,
`p_{l+1} = b` and an edge `p_i → p_{i+1}` of `G` for every `i ≤ l` (the lists of
`Digraph.paths` with first vertex `a` and last vertex `b`).

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (the path set `P_{1,N}`) and Materials and methods (the path sets `P_{1,x}`). -/
def pathsBetween {V : Type*} [Finite V] (G : Digraph V) (a b : V) : Finset (List V) :=
  (Digraph.finite_paths (G := G)).subset
    (t := {p | p ∈ G.paths ∧ p.head? = some a ∧ p.getLast? = some b}) (fun _ hp => hp.1)
    |>.toFinset

/-- **Path graph.** The digraph on `Fin (n + 1)` whose only edges are `i → i + 1`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (the path graph, Fig 2). -/
def pathGraph (n : ℕ) : Digraph (Fin (n + 1)) where
  Adj i j := (j : ℕ) = i + 1

instance (n : ℕ) : DecidableRel (pathGraph n).Adj := fun i j =>
  inferInstanceAs (Decidable ((j : ℕ) = i + 1))

namespace Model

variable {V : Type*}

/-- **Fitness of a type.** `λ(x) = α(x) - β(x)`, the division rate minus the death rate of a
type-`x` cell.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework. -/
def fitness (M : Model V) (x : V) : ℝ := (M.birth x : ℝ) - M.death x

/-- **Root fitness.** `λ = λ(1)`, the fitness of the root type.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework. -/
def rootFitness (M : Model V) : ℝ := M.fitness M.root

open scoped Classical in
/-- **Event rates.** The rate of each event at the population vector `n`: `α(x) n_x` for the
division of a type-`x` cell, `β(x) n_x` for its death, and `ν(x, y) n_x` for the production of
a type-`y` cell by a type-`x` cell when `x → y` is an edge of the type graph (`0` otherwise).

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (cells act independently with the per-cell rates `α(x)`, `β(x)`, `ν(x, y)`). -/
def eventRate (M : Model V) (e : Event V) (n : V → ℕ) : ℝ :=
  match e with
  | Sum.inl x => (M.birth x : ℝ) * n x
  | Sum.inr (Sum.inl x) => (M.death x : ℝ) * n x
  | Sum.inr (Sum.inr (x, y)) => (if M.graph.Adj x y then (M.trans x y : ℝ) else 0) * n x

/-- **Event rates are nonnegative.** For every model `M`, every event `e` and every population
vector `n`, the rate of `e` at `n` is nonnegative.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (per-cell rates `α(x)`, `β(x)`, `ν(x, y)`). -/
theorem eventRate_nonneg (M : Model V) (e : Event V) (n : V → ℕ) : 0 ≤ M.eventRate e n := by
  rcases e with x | x | ⟨x, y⟩
  · exact mul_nonneg (M.birth x).coe_nonneg (Nat.cast_nonneg _)
  · exact mul_nonneg (M.death x).coe_nonneg (Nat.cast_nonneg _)
  · refine mul_nonneg ?_ (Nat.cast_nonneg _)
    split_ifs
    · exact (M.trans x y).coe_nonneg
    · exact le_rfl

variable [Fintype V] [DecidableEq V]

/-- **Law of the randomness driving the process.** The law of the i.i.d. steps of the
jump-chain/holding-time construction of the type-graph process on population vectors
`V → ℕ`, with event rates `Model.eventRate` and successors `eventSucc`: each step is a random
jump map with independent coordinates distributed as the state after the next event from each
population vector, and an independent exponential clock of rate `1`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (the multitype branching process). -/
def inputMeasure (M : Model V) : Measure (ℕ → ((V → ℕ) → V → ℕ) × ℝ) :=
  JumpHold.inputMeasure (EventJumpHold.jumpPMF M.eventRate eventSucc M.eventRate_nonneg)

/-- **Initial population.** `z` cells of the root type and none of any other type, that is
`Z_x(0) = z δ_{x,1}`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework. -/
def initialState (M : Model V) (z : ℕ) : V → ℕ := Pi.single M.root z

/-- **Population vector at time `t`.** `M.population z ω t x` is the number `Z_x(t)` of type-`x`
cells at time `t` of the process started from `z` root cells, built from the steps `ω` by the
jump-chain/holding-time path `JumpHold.path` with holding rate `EventJumpHold.holdRate` of the
event rates. Each step is one event, so holding times separate events rather than changes of
state; at a population vector of total rate `0` the construction uses the holding rate `1` and
keeps the vector. At times `t < 0`, and at or after an explosion time of the step sequence, the
value is the initial population (the conventions of `JumpHold.path`).

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (`Z_x(t)`). -/
def population (M : Model V) (z : ℕ) (ω : ℕ → ((V → ℕ) → V → ℕ) × ℝ) (t : ℝ) : V → ℕ :=
  JumpHold.path (EventJumpHold.holdRate M.eventRate) (M.initialState z) ω t

/-- **Target hitting time.** `T = inf {t ≥ 0 | Z_N(t) > 0}`, the first time the target type is
populated, valued in `ℝ≥0∞`: it is `∞` if the target is never populated.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework, equation (1). -/
def hittingTime (M : Model V) (z : ℕ) (ω : ℕ → ((V → ℕ) → V → ℕ) × ℝ) : ℝ≥0∞ :=
  ⨅ (t : ℝ) (_ : 0 ≤ t ∧ 0 < M.population z ω t M.target), ENNReal.ofReal t

/-- **Fitness-cost product along a path.** For a vertex list `(p₁, …, p_m)`, the product
`∏_{i=1}^{m-1} ν(p_i, p_{i+1}) / (λ - λ(p_i))` over its consecutive pairs; lists with fewer
than two vertices give the empty product `1`. Division by `0` gives `0`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework, equation (2) (the factors after the first). -/
def tailWeight (M : Model V) : List V → ℝ
  | a :: b :: rest => (M.trans a b : ℝ) / (M.rootFitness - M.fitness a) * tailWeight M (b :: rest)
  | _ => 1

/-- **Path weight.** For a path `p = (p₁, p₂, …, p_{l+1})`,
`w(p) = ν(p₁, p₂) ∏_{i=2}^{l} ν(p_i, p_{i+1}) / (λ - λ(p_i))`, the transition rates along the
path divided by the fitness costs `λ - λ(p_i)` of its interior vertices. Lists with fewer than
two vertices have weight `1`. Division by `0` gives `0`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework, equation (2). -/
def pathWeight (M : Model V) : List V → ℝ
  | a :: b :: rest => (M.trans a b : ℝ) * M.tailWeight (b :: rest)
  | _ => 1

/-- **Total weight of a vertex.** `φ_x = ∑_{p ∈ P_{1,x}} w(p)`, the sum of the path weights of
the paths of the type graph from the root to `x`. For `x = N` it is the total weight `φ_N` of
the target.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework, equation (3), and Materials and methods (`φ_x`). -/
def totalWeight (M : Model V) (x : V) : ℝ :=
  ∑ p ∈ pathsBetween M.graph M.root x, M.pathWeight p

/-- **Growth amplitude of a type.** `Φ_1 = 1` at the root and `Φ_x = φ_x / (λ - λ(x))` at every
other vertex (the source uses it for the non-target types). Division by `0` gives `0`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Materials and methods (`Φ_x`). -/
def growthAmplitude (M : Model V) (x : V) : ℝ :=
  if x = M.root then 1 else M.totalWeight x / (M.rootFitness - M.fitness x)

/-- **Time centring.** `μ = (1/λ) log (λ² / (α φ_N))`, with `λ`, `α` the root's fitness and
division rate and `φ_N` the total weight of the target. The Lean value uses `log 0 = 0`,
`log (-x) = log x` and `x / 0 = 0`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Theorem 1 (`μ`). -/
def centring (M : Model V) : ℝ :=
  Real.log (M.rootFitness ^ 2 / ((M.birth M.root : ℝ) * M.totalWeight M.target)) / M.rootFitness

/-- **Approximate survival function of equation (5).** For `z` initial root cells and a
time `t`, the value `((λ/α) / (1 + e^{λ t} φ_N α / λ²) + β/α)^z` with the root's `λ`, `α`,
`β` and the total weight `φ_N` of the target. Division by `0` gives `0`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
equation (5) (right-hand side). -/
def approxSurvival (M : Model V) (z : ℕ) (t : ℝ) : ℝ :=
  ((M.rootFitness / M.birth M.root) /
      (1 + Real.exp (M.rootFitness * t) * M.totalWeight M.target * M.birth M.root /
        M.rootFitness ^ 2) + M.death M.root / M.birth M.root) ^ z

/-- **Changed target seeding rates.** The model with the same graph, root, target, division and
death rates, in which the transition rate into the target from each vertex `x` is `s x`
(`ν(x, N) = s(x)`), and every other transition rate is unchanged.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, Time
until target vertex is populated (the target seeding transition rates `ν(x, N)`). -/
def withSeeding (M : Model V) (s : V → ℝ≥0) : Model V :=
  { M with trans := fun x y => if y = M.target then s x else M.trans x y }

end Model

/-- **Standing assumptions of the source.** The type graph is acyclic, the root differs from the
target, the root fitness is positive, `λ > 0`, and every type other than the root and the target
is less fit than the root, `λ(x) < λ`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (`λ > 0`, `λ(x) < λ` for `2 ≤ x ≤ N - 1`, and the acyclic setting). -/
structure Model.Assumptions {V : Type*} (M : Model V) : Prop where
  /-- The type graph has no directed cycle. -/
  acyclic : M.graph.IsAcyclic
  /-- The root is not the target. -/
  root_ne_target : M.root ≠ M.target
  /-- The root fitness is positive. -/
  rootFitness_pos : 0 < M.rootFitness
  /-- Every type other than the root and the target is less fit than the root. -/
  fitness_lt : ∀ x, x ≠ M.root → x ≠ M.target → M.fitness x < M.rootFitness

/-- **Path-graph model.** The model on the path graph `0 → 1 → ⋯ → n + 1` (the source's
vertices `1, …, N` with `N = n + 2`) with root `0`, target `n + 1`, division rates `a i`, death
rates `b i` and transition rate `u i` out of each vertex `i` (used on the edge `i → i + 1`).

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (the running path-graph example). -/
def pathModel (n : ℕ) (a b u : ℕ → ℝ≥0) : Model (Fin (n + 2)) where
  graph := pathGraph (n + 1)
  root := 0
  target := Fin.last (n + 1)
  birth i := a i
  death i := b i
  trans i _ := u i

instance (n : ℕ) (a b u : ℕ → ℝ≥0) : DecidableRel (pathModel n a b u).graph.Adj :=
  inferInstanceAs (DecidableRel (pathGraph (n + 1)).Adj)

variable {V : Type*}

/-- **Membership in a path set.** For a digraph `G` on a finite vertex type and vertices `a`,
`b`, a list `p` lies in `pathsBetween G a b` exactly when consecutive vertices of `p` are joined
by edges of `G`, `p` has no repeated vertex, its first vertex is `a` and its last vertex is `b`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (the path set `P_{1,N}`). -/
theorem mem_pathsBetween [Finite V] {G : Digraph V} {a b : V} {p : List V} :
    p ∈ pathsBetween G a b ↔
      p.IsChain G.Adj ∧ p.Nodup ∧ p.head? = some a ∧ p.getLast? = some b := by
  rw [pathsBetween, Set.Finite.mem_toFinset]
  simp [Digraph.paths, and_assoc]

/-- **Paths from a vertex to itself.** For every digraph `G` on a finite type and every vertex
`a`, the only path from `a` to `a` is the one-vertex list `[a]`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (paths have distinct vertices). -/
theorem pathsBetween_self [Finite V] (G : Digraph V) (a : V) : pathsBetween G a a = {[a]} := by
  ext p
  rw [mem_pathsBetween, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hnd, hh, hl⟩
    rcases p with _ | ⟨c, q⟩
    · simp at hh
    · have hc : c = a := by simpa using hh
      subst hc
      rcases q with _ | ⟨d, q'⟩
      · rfl
      · exfalso
        rw [List.getLast?_cons_cons] at hl
        exact (List.nodup_cons.mp hnd).1 (List.mem_of_getLast? hl)
  · rintro rfl
    exact ⟨List.isChain_singleton a, List.nodup_singleton a, rfl, by simp⟩

private theorem reflTransGen_of_mem_of_getLast? {R : V → V → Prop} :
    ∀ {l : List V} {x y : V}, l.IsChain R → y ∈ l → l.getLast? = some x →
      Relation.ReflTransGen R y x
  | [], _, _, _, hy, _ => by simp at hy
  | [c], x, y, _, hy, hl => by
      simp only [List.mem_singleton] at hy
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      rw [hy, hl]
  | c :: d :: l, x, y, hch, hy, hl => by
      rw [List.isChain_cons_cons] at hch
      rw [List.getLast?_cons_cons] at hl
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Relation.ReflTransGen.head hch.1
          (reflTransGen_of_mem_of_getLast? hch.2 (by simp) hl)
      · exact reflTransGen_of_mem_of_getLast? hch.2 hy hl

namespace Model

/-- **Appending a vertex to a fitness-cost product.** For a model `M`, vertices `b`, `y` and a
list `q`, appending `y` to `b :: q` multiplies its fitness-cost product by
`ν(x, y) / (λ - λ(x))`, where `x` is the last vertex of `b :: q`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework, equation (2). -/
theorem tailWeight_append_singleton (M : Model V) (y : V) :
    ∀ (b : V) (q : List V), M.tailWeight ((b :: q) ++ [y]) =
      M.tailWeight (b :: q) * ((M.trans ((b :: q).getLast (List.cons_ne_nil b q)) y : ℝ) /
        (M.rootFitness - M.fitness ((b :: q).getLast (List.cons_ne_nil b q))))
  | b, [] => by simp [tailWeight]
  | b, c :: q => by
      have ih := tailWeight_append_singleton M y c q
      simp only [List.cons_append] at ih ⊢
      simp only [tailWeight, ih, List.getLast_cons_cons]
      ring

/-- **Appending a vertex to a path weight.** For a model `M`, vertices `a`, `b`, `y` and a list
`q`, appending `y` to the list `a :: b :: q` multiplies its path weight by
`ν(x, y) / (λ - λ(x))`, where `x` is the last vertex of `b :: q`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework, equation (2). -/
theorem pathWeight_append_singleton (M : Model V) (a b : V) (q : List V) (y : V) :
    M.pathWeight ((a :: b :: q) ++ [y]) =
      M.pathWeight (a :: b :: q) *
        ((M.trans ((b :: q).getLast (List.cons_ne_nil b q)) y : ℝ) /
          (M.rootFitness - M.fitness ((b :: q).getLast (List.cons_ne_nil b q)))) := by
  have h := M.tailWeight_append_singleton y b q
  simp only [List.cons_append] at h ⊢
  simp only [pathWeight, h]
  ring

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **Total weight of the root.** For every model `M`, `φ_1 = 1`: the only path from the root to
itself is the one-vertex path, of weight `1`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework, equations (2)–(3), and Materials and methods (`Φ_1 = 1`). -/
theorem totalWeight_root (M : Model V) : M.totalWeight M.root = 1 := by
  simp [totalWeight, pathsBetween_self, pathWeight]

/-- **Last-edge recursion for total weights.** For a model `M` whose type graph is acyclic, and
every vertex `y` other than the root,

$$\varphi_y = \sum_{x \to y} \Phi_x\, \nu(x, y),$$

the sum over the parents `x` of `y` in the type graph, with `Φ_1 = 1` at the root and
`Φ_x = φ_x / (λ - λ(x))` at every other vertex.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework, equations (2)–(3), and Materials and methods (`φ_x`, `Φ_x`). -/
theorem totalWeight_eq_sum_parents (M : Model V) [DecidableRel M.graph.Adj]
    (hG : M.graph.IsAcyclic) {y : V} (hy : y ≠ M.root) :
    M.totalWeight y = ∑ x ∈ M.graph.parentsOf y, M.growthAmplitude x * M.trans x y := by
  have hR : ∀ x ∈ M.graph.parentsOf y, M.growthAmplitude x * M.trans x y =
      ∑ q ∈ pathsBetween M.graph M.root x, M.pathWeight (q ++ [y]) := by
    intro x _
    by_cases hxr : x = M.root
    · rw [hxr, pathsBetween_self, Finset.sum_singleton]
      simp [growthAmplitude, pathWeight, tailWeight]
    · have hsum : ∀ q ∈ pathsBetween M.graph M.root x, M.pathWeight (q ++ [y]) =
          M.pathWeight q * ((M.trans x y : ℝ) / (M.rootFitness - M.fitness x)) := by
        intro q hq
        obtain ⟨-, -, hh, hl⟩ := mem_pathsBetween.mp hq
        rcases q with _ | ⟨c, _ | ⟨d, q'⟩⟩
        · simp at hh
        · simp only [List.head?_cons, Option.some.injEq] at hh
          simp only [List.getLast?_singleton, Option.some.injEq] at hl
          exact absurd (hl ▸ hh) hxr
        · have hlast : (d :: q').getLast (List.cons_ne_nil d q') = x := by
            rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil d q')]
              at hl
            exact Option.some_injective _ hl
          rw [M.pathWeight_append_singleton, hlast]
      rw [Finset.sum_congr rfl hsum, ← Finset.sum_mul]
      simp only [growthAmplitude, hxr, ↓reduceIte, totalWeight]
      ring
  have hL : M.totalWeight y = ∑ xq ∈ (M.graph.parentsOf y).sigma
      (fun x => pathsBetween M.graph M.root x), M.pathWeight (xq.2 ++ [y]) := by
    rw [totalWeight]
    symm
    refine Finset.sum_nbij' (fun xq => xq.2 ++ [y])
      (fun p => ⟨p.dropLast.getLastD y, p.dropLast⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x, q⟩ hxq
      rw [Finset.mem_sigma, Digraph.mem_parentsOf, mem_pathsBetween] at hxq
      obtain ⟨hxy, hch, hnd, hh, hl⟩ := hxq
      have hyq : y ∉ q := fun hyq =>
        hG y (Relation.TransGen.tail' (reflTransGen_of_mem_of_getLast? hch hyq hl) hxy)
      refine mem_pathsBetween.mpr ⟨?_, ?_, ?_, List.getLast?_concat⟩
      · refine hch.append (List.isChain_singleton y) ?_
        intro x' hx' y' hy'
        rw [hl, Option.mem_def, Option.some_inj] at hx'
        simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hy'
        rw [← hx', ← hy']
        exact hxy
      · refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton y, ?_⟩
        intro a ha b hb hab
        rw [List.mem_singleton] at hb
        exact hyq (hb ▸ hab ▸ ha)
      · rw [List.head?_append, hh]
        rfl
    · intro p hp
      obtain ⟨hch, hnd, hh, hl⟩ := mem_pathsBetween.mp hp
      have hp_eq : p.dropLast ++ [y] = p := List.dropLast_append_getLast? y hl
      rw [← hp_eq] at hch hnd hh
      rcases hq : p.dropLast with _ | ⟨c, q'⟩
      · rw [hq, List.nil_append] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        exact absurd hh hy
      · rw [hq] at hch hnd hh
        have hx : (c :: q').getLast? = some ((c :: q').getLast (List.cons_ne_nil c q')) :=
          List.getLast?_eq_some_getLast _
        refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
        · simp only [List.getLastD_eq_getLast?, hx, Option.getD_some]
          rw [Digraph.mem_parentsOf]
          exact (List.isChain_append.mp hch).2.2 _ hx y rfl
        · simp only [List.getLastD_eq_getLast?, hx, Option.getD_some]
          refine mem_pathsBetween.mpr ⟨hch.left_of_append, hnd.of_append_left, ?_, hx⟩
          simpa using hh
    · rintro ⟨x, q⟩ hxq
      rw [Finset.mem_sigma, mem_pathsBetween] at hxq
      obtain ⟨-, -, -, -, hl⟩ := hxq
      simp only [List.dropLast_concat, List.getLastD_eq_getLast?, hl, Option.getD_some]
    · intro p hp
      obtain ⟨-, -, -, hl⟩ := mem_pathsBetween.mp hp
      exact List.dropLast_append_getLast? y hl
    · intro _ _
      rfl
  rw [hL, Finset.sum_sigma]
  exact (Finset.sum_congr rfl hR).symm

end Model

/-- **The path graph is acyclic.** For every `n`, the path graph on `Fin (n + 1)`, with edges
`i → i + 1`, has no directed cycle.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (the path graph, Fig 2, in the acyclic setting). -/
theorem pathGraph_isAcyclic (n : ℕ) : (pathGraph n).IsAcyclic := by
  have key : ∀ a b, Relation.TransGen (pathGraph n).Adj a b → (a : ℕ) < b := by
    intro a b h
    induction h with
    | single hab => simp only [pathGraph] at hab; omega
    | tail _ hbc ih => simp only [pathGraph] at hbc; omega
  exact fun v hv => lt_irrefl _ (key v v hv)

private theorem prod_shift_aux (f g : ℕ → ℝ) : ∀ n : ℕ,
    (∏ j ∈ range n, f j / g j) * f n = f 0 * ∏ j ∈ range n, f (j + 1) / g j
  | 0 => by simp
  | n + 1 => by
      rw [prod_range_succ, prod_range_succ, ← mul_assoc, ← prod_shift_aux f g n]
      ring

/-- **The hitting-time limit function is antitone.** For root rates `0 ≤ β < α` and every
number `z` of initial root cells, `t ↦ ((λ/α) / (1 + e^{λ t}) + β/α)^z` (with `λ = α - β`) is
antitone.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Theorem 1, equation (4). -/
theorem hittingLimit_antitone {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (z : ℕ) :
    Antitone (hittingLimit a b z) := by
  intro s t hst
  have ha : 0 < a := hb.trans_lt hba
  have hc : 0 ≤ (a - b) / a := div_nonneg (by linarith) ha.le
  have h0 : 0 ≤ (a - b) / a / (1 + Real.exp ((a - b) * t)) + b / a :=
    add_nonneg (div_nonneg hc (by positivity)) (div_nonneg hb ha.le)
  have he : Real.exp ((a - b) * s) ≤ Real.exp ((a - b) * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst (by linarith))
  have hd := div_le_div_of_nonneg_left hc (by positivity : (0 : ℝ) < 1 + Real.exp ((a - b) * s))
    (by linarith : 1 + Real.exp ((a - b) * s) ≤ 1 + Real.exp ((a - b) * t))
  exact pow_le_pow_left₀ h0 (by linarith) z

/-- **The hitting-time limit function is continuous.** For all reals `a`, `b` and every `z`,
the function `t ↦ (((a - b)/a) / (1 + e^{(a - b) t}) + b/a)^z` is continuous.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Theorem 1, equation (4). -/
theorem continuous_hittingLimit (a b : ℝ) (z : ℕ) : Continuous (hittingLimit a b z) := by
  unfold hittingLimit
  exact ((continuous_const.div (continuous_const.add
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    fun t => (by positivity : (0 : ℝ) < 1 + Real.exp ((a - b) * t)).ne').add
    continuous_const).pow z

/-- **The hitting-time limit function tends to `1` in the past.** For root rates `0 ≤ β < α`
and every `z`, `((λ/α) / (1 + e^{λ t}) + β/α)^z → 1` as `t → -∞` (with `λ = α - β`).

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Theorem 1, equation (4). -/
theorem tendsto_hittingLimit_atBot {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (z : ℕ) :
    Tendsto (hittingLimit a b z) atBot (𝓝 1) := by
  have ha : 0 < a := hb.trans_lt hba
  have he : Tendsto (fun t => Real.exp ((a - b) * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by linarith))
  have h := (((tendsto_const_nhds (x := (a - b) / a)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add he) (by norm_num)).add
    (tendsto_const_nhds (x := b / a))).pow z
  have hv : (a - b) / a / (1 + 0) + b / a = 1 := by
    rw [add_zero, div_one, ← add_div, sub_add_cancel, div_self ha.ne']
  unfold hittingLimit
  rw [hv, one_pow] at h
  exact h

/-- **The hitting-time limit function tends to `(β/α)^z` in the future.** For root rates
`β < α` and every `z`, `((λ/α) / (1 + e^{λ t}) + β/α)^z → (β/α)^z` as `t → ∞` (with
`λ = α - β`).

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Theorem 1, equation (4), and equation (6). -/
theorem tendsto_hittingLimit_atTop {a b : ℝ} (hba : b < a) (z : ℕ) :
    Tendsto (hittingLimit a b z) atTop (𝓝 ((b / a) ^ z)) := by
  have he : Tendsto (fun t => 1 + Real.exp ((a - b) * t)) atTop atTop :=
    tendsto_atTop_add_const_left _ 1
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith)))
  have h := (((tendsto_const_nhds (x := (a - b) / a)).div_atTop he).add
    (tendsto_const_nhds (x := b / a))).pow z
  rw [zero_add] at h
  unfold hittingLimit
  exact h

/-- **Hitting-time limit function at zero without death.** For a root division rate `α > 0`,
root death rate `β = 0` and one initial root cell, the function of equation (4) takes the value
`1/2` at `t = 0`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Theorem 1 and the discussion of the centring term `μ` (case `β = 0`, `z = 1`). -/
theorem hittingLimit_zero_one_zero {a : ℝ} (ha : 0 < a) : hittingLimit a 0 1 0 = 1 / 2 := by
  norm_num [hittingLimit, ha.ne']

/-- **Erlang laws are probability measures.** For every `k ∈ ℕ` and every rate `r > 0`, the law
of the sum of `k` independent exponential variables of rate `r` is a probability measure.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Materials and methods, Theorem 3 (`W` is a sum of independent exponential variables). -/
theorem isProbabilityMeasure_erlangMeasure (k : ℕ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (erlangMeasure k r) := by
  have := isProbabilityMeasure_expMeasure hr
  unfold erlangMeasure
  infer_instance

/-- **The binomial–Erlang mixture is a probability measure.** For every `z ∈ ℕ`, every success
probability `0 ≤ p ≤ 1` and every rate `r > 0`, the mixture
`∑_{k=0}^{z} C(z, k) p^k (1 - p)^{z-k} · erlangMeasure k r` has total mass `1`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Materials and methods, Theorem 3 (the law of `W`). -/
theorem isProbabilityMeasure_binomialErlangMeasure (z : ℕ) {p r : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hr : 0 < r) : IsProbabilityMeasure (binomialErlangMeasure z p r) := by
  constructor
  have hq : 0 ≤ 1 - p := by linarith
  have hw : ∀ k ∈ range (z + 1), 0 ≤ (z.choose k : ℝ) * p ^ k * (1 - p) ^ (z - k) :=
    fun k _ => by positivity
  have hsum : ∑ k ∈ range (z + 1), (z.choose k : ℝ) * p ^ k * (1 - p) ^ (z - k) = 1 := by
    calc ∑ k ∈ range (z + 1), (z.choose k : ℝ) * p ^ k * (1 - p) ^ (z - k)
        = ∑ m ∈ range (z + 1), p ^ m * (1 - p) ^ (z - m) * (z.choose m : ℝ) :=
          Finset.sum_congr rfl fun k _ => by ring
      _ = (p + (1 - p)) ^ z := (add_pow p (1 - p) z).symm
      _ = 1 := by rw [add_sub_cancel, one_pow]
  have hE : ∀ k, erlangMeasure k r Set.univ = 1 := fun k => by
    have := isProbabilityMeasure_erlangMeasure k hr
    exact measure_univ
  simp only [binomialErlangMeasure, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, hE, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hw, hsum, ENNReal.ofReal_one]

namespace Model

/-- **Growth amplitudes on the path graph.** For the path-graph model with division rates `a`,
death rates `b` and edge rates `u`, and every vertex `k` of `0 → 1 → ⋯ → n + 1`,

$$\Phi_k = \prod_{j < k} \frac{u_j}{\lambda - \lambda_{j+1}},$$

where `λ_j = a_j - b_j` and `λ = λ_0` (at the target this is the same formula, `φ/(λ - λ(x))`).

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Materials and methods (`Φ_x` for the path graph). -/
theorem growthAmplitude_pathModel (n : ℕ) (a b u : ℕ → ℝ≥0) (k : Fin (n + 2)) :
    (pathModel n a b u).growthAmplitude k =
      ∏ j ∈ range k, (u j : ℝ) / (((a 0 : ℝ) - b 0) - ((a (j + 1) : ℝ) - b (j + 1))) := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero => simp [growthAmplitude, pathModel]
  | succ k ih =>
    have hk' : k < n + 2 := by omega
    have hne : (⟨k + 1, hk⟩ : Fin (n + 2)) ≠ (pathModel n a b u).root := by
      simp [pathModel, Fin.ext_iff]
    have hpar : (pathModel n a b u).graph.parentsOf ⟨k + 1, hk⟩ = {⟨k, hk'⟩} := by
      ext x
      rw [Digraph.mem_parentsOf, Finset.mem_singleton]
      simp only [pathModel, pathGraph, Fin.ext_iff]
      omega
    simp only [growthAmplitude, hne, ↓reduceIte]
    rw [totalWeight_eq_sum_parents _ (pathGraph_isAcyclic _) hne, hpar, Finset.sum_singleton,
      ih hk', Finset.prod_range_succ]
    simp only [pathModel, rootFitness, fitness, Fin.val_zero]
    ring

/-- **Total weight of the target on the path graph.** For the path-graph model with division
rates `a`, death rates `b` and edge rates `u`, the total weight of the target `n + 1` is

$$\varphi_{n+1} = u_0 \prod_{j < n} \frac{u_{j+1}}{\lambda - \lambda_{j+1}},$$

where `λ_j = a_j - b_j` and `λ = λ_0`; in the source's numbering this is
`ϕ_N = ν(1, 2) ∏_{i=2}^{N-1} ν(i, i+1)/(λ - λ(i))`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (the path-graph example after equation (3)). -/
theorem totalWeight_pathModel_target (n : ℕ) (a b u : ℕ → ℝ≥0) :
    (pathModel n a b u).totalWeight (Fin.last (n + 1)) =
      u 0 * ∏ j ∈ range n,
        (u (j + 1) : ℝ) / (((a 0 : ℝ) - b 0) - ((a (j + 1) : ℝ) - b (j + 1))) := by
  have hn : n < n + 2 := by omega
  have hne : Fin.last (n + 1) ≠ (pathModel n a b u).root := by
    simp [pathModel, Fin.ext_iff]
  have hpar : (pathModel n a b u).graph.parentsOf (Fin.last (n + 1)) = {⟨n, hn⟩} := by
    ext x
    rw [Digraph.mem_parentsOf, Finset.mem_singleton]
    simp only [pathModel, pathGraph, Fin.ext_iff, Fin.val_last]
    omega
  rw [totalWeight_eq_sum_parents _ (pathGraph_isAcyclic _) hne, hpar, Finset.sum_singleton,
    growthAmplitude_pathModel]
  exact prod_shift_aux (fun j => (u j : ℝ))
    (fun j => ((a 0 : ℝ) - b 0) - ((a (j + 1) : ℝ) - b (j + 1))) n

/-- **Time centring on the path graph.** For the path-graph model with division rates `a`,
death rates `b` and edge rates `u`, write `λ_j = a_j - b_j` and `λ = λ_0`. If `λ > 0`, `u_j > 0`
for every `j ≤ n`, and `λ_j < λ` for every `1 ≤ j ≤ n`, then

$$\mu = \frac{1}{\lambda} \log \frac{\lambda^2}{a_0 u_0} +
  \frac{1}{\lambda} \sum_{j < n} \log \frac{\lambda - \lambda_{j+1}}{u_{j+1}}.$$

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
equation (9) (right-hand side). -/
theorem centring_pathModel (n : ℕ) (a b u : ℕ → ℝ≥0) (hlam : 0 < (a 0 : ℝ) - b 0)
    (hu : ∀ j ≤ n, 0 < u j) (hfit : ∀ j, 1 ≤ j → j ≤ n → (a j : ℝ) - b j < (a 0 : ℝ) - b 0) :
    (pathModel n a b u).centring =
      1 / ((a 0 : ℝ) - b 0) * Real.log (((a 0 : ℝ) - b 0) ^ 2 / (a 0 * u 0)) +
        1 / ((a 0 : ℝ) - b 0) * ∑ j ∈ range n,
          Real.log ((((a 0 : ℝ) - b 0) - ((a (j + 1) : ℝ) - b (j + 1))) / u (j + 1)) := by
  have ha : 0 < (a 0 : ℝ) := by have := (b 0).coe_nonneg; linarith
  have hd : ∀ j ∈ range n, 0 < ((a 0 : ℝ) - b 0) - ((a (j + 1) : ℝ) - b (j + 1)) := by
    intro j hj
    rw [mem_range] at hj
    have := hfit (j + 1) (by omega) (by omega)
    linarith
  have hu' : ∀ j ∈ range n, (0 : ℝ) < u (j + 1) := fun j hj => by
    rw [mem_range] at hj
    exact_mod_cast hu (j + 1) (by omega)
  have hu0 : (0 : ℝ) < u 0 := by exact_mod_cast hu 0 (Nat.zero_le _)
  have hPpos : 0 < ∏ j ∈ range n,
      (u (j + 1) : ℝ) / (((a 0 : ℝ) - b 0) - ((a (j + 1) : ℝ) - b (j + 1))) :=
    prod_pos fun j hj => div_pos (hu' j hj) (hd j hj)
  have hc : (pathModel n a b u).centring =
      Real.log (((a 0 : ℝ) - b 0) ^ 2 / (a 0 * (u 0 * ∏ j ∈ range n,
        (u (j + 1) : ℝ) / (((a 0 : ℝ) - b 0) - ((a (j + 1) : ℝ) - b (j + 1)))))) /
        ((a 0 : ℝ) - b 0) := by
    have ht : (pathModel n a b u).target = Fin.last (n + 1) := rfl
    rw [centring, ht, totalWeight_pathModel_target]
    simp only [pathModel, rootFitness, fitness, Fin.val_zero]
  rw [hc]
  set L := (a 0 : ℝ) - b 0 with hL
  set P := ∏ j ∈ range n, (u (j + 1) : ℝ) / (L - ((a (j + 1) : ℝ) - b (j + 1))) with hP
  have hsplit : L ^ 2 / (a 0 * (u 0 * P)) = L ^ 2 / (a 0 * u 0) * P⁻¹ := by
    field_simp
  rw [hsplit, Real.log_mul (by positivity) (by positivity), hP, ← Finset.prod_inv_distrib,
    Real.log_prod]
  · simp only [inv_div]
    ring
  · intro j hj
    exact (inv_pos.mpr (div_pos (hu' j hj) (hd j hj))).ne'

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **Approximation and limit law.** For a model `M` with positive root fitness `λ > 0` and
positive total target weight `φ_N > 0`, every `z` and every time `t`,

$$\Big(\frac{\lambda/\alpha}{1 + e^{\lambda t} \varphi_N \alpha / \lambda^2} +
  \frac{\beta}{\alpha}\Big)^z = \Big(\frac{\lambda/\alpha}{1 + e^{\lambda (t - \mu)}} +
  \frac{\beta}{\alpha}\Big)^z,$$

the right-hand side of equation (4) at `t - μ`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Theorem 1, equations (4) and (5). -/
theorem approxSurvival_eq_hittingLimit (M : Model V) (hlam : 0 < M.rootFitness)
    (hφ : 0 < M.totalWeight M.target) (z : ℕ) (t : ℝ) :
    M.approxSurvival z t = hittingLimit (M.birth M.root) (M.death M.root) z (t - M.centring) := by
  have hlameq : (M.birth M.root : ℝ) - M.death M.root = M.rootFitness := rfl
  have hα : 0 < (M.birth M.root : ℝ) := by
    have := (M.death M.root).coe_nonneg
    linarith
  have hpos : 0 < M.rootFitness ^ 2 / ((M.birth M.root : ℝ) * M.totalWeight M.target) := by
    positivity
  have hlm : M.rootFitness * M.centring =
      Real.log (M.rootFitness ^ 2 / ((M.birth M.root : ℝ) * M.totalWeight M.target)) := by
    rw [centring]
    field_simp
  have hexp : Real.exp (M.rootFitness * (t - M.centring)) =
      Real.exp (M.rootFitness * t) * M.totalWeight M.target * M.birth M.root /
        M.rootFitness ^ 2 := by
    rw [mul_sub, hlm, Real.exp_sub, Real.exp_log hpos, div_div_eq_mul_div]
    ring
  rw [approxSurvival, hittingLimit, hlameq, hexp]

omit [DecidableEq V] in
/-- **Median of the approximation without death.** For a model `M` with positive root fitness
`λ > 0`, positive total target weight `φ_N > 0`, root death rate `β = 0` and one initial root
cell, the approximation `(λ/α) / (1 + e^{λ t} φ_N α / λ²) + β/α` of equation (5) equals `1/2`
at `t = μ`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
discussion of the centring term `μ` after equation (6) (case `β = 0`, `z = 1`). -/
theorem approxSurvival_centring_eq_half (M : Model V) (hlam : 0 < M.rootFitness)
    (hφ : 0 < M.totalWeight M.target) (hβ : M.death M.root = 0) :
    M.approxSurvival 1 M.centring = 1 / 2 := by
  have hα : 0 < (M.birth M.root : ℝ) := by
    have h : M.rootFitness = (M.birth M.root : ℝ) - M.death M.root := rfl
    rw [hβ, NNReal.coe_zero, sub_zero] at h
    rw [← h]
    exact hlam
  rw [M.approxSurvival_eq_hittingLimit hlam hφ, sub_self, hβ, NNReal.coe_zero]
  exact hittingLimit_zero_one_zero hα

omit [DecidableEq V] in
/-- **The approximation tends to `(β/α)^z`.** For a model `M` with positive root fitness `λ > 0`
and positive total target weight `φ_N > 0`, and every `z`, the approximation
`((λ/α) / (1 + e^{λ t} φ_N α / λ²) + β/α)^z` tends to `(β/α)^z` as `t → ∞`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
equations (5) and (6). -/
theorem tendsto_approxSurvival_atTop (M : Model V) (hlam : 0 < M.rootFitness)
    (hφ : 0 < M.totalWeight M.target) (z : ℕ) :
    Tendsto (M.approxSurvival z) atTop
      (𝓝 (((M.death M.root : ℝ) / M.birth M.root) ^ z)) := by
  have hba : (M.death M.root : ℝ) < M.birth M.root := by
    have h : M.rootFitness = (M.birth M.root : ℝ) - M.death M.root := rfl
    linarith
  have h := (tendsto_hittingLimit_atTop hba z).comp
    (tendsto_atTop_add_const_right _ (-M.centring) tendsto_id)
  refine Tendsto.congr (fun t => ?_) h
  simp only [Function.comp_apply, id, ← sub_eq_add_neg]
  exact (M.approxSurvival_eq_hittingLimit hlam hφ z t).symm

omit [Fintype V] in
/-- **Seeding rates and fitness-cost products.** For a model `M`, seeding rates `s` and a list
`l` whose tail does not contain the target, the fitness-cost product of `l` is the same in
`M.withSeeding s` as in `M`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, Time
until target vertex is populated (the target seeding transition rates). -/
theorem tailWeight_withSeeding (M : Model V) (s : V → ℝ≥0) :
    ∀ l : List V, M.target ∉ l.tail → (M.withSeeding s).tailWeight l = M.tailWeight l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
      have hb : b ≠ M.target := fun hb => h (by simp [hb])
      have hrest : M.target ∉ (b :: rest).tail := fun hr => h (List.mem_cons_of_mem _ hr)
      simp only [tailWeight, M.tailWeight_withSeeding s (b :: rest) hrest]
      simp [withSeeding, hb, rootFitness, fitness]

omit [Fintype V] in
/-- **Seeding rates and path weights.** For a model `M`, seeding rates `s` and a list `p` whose
tail does not contain the target, the path weight of `p` is the same in `M.withSeeding s` as in
`M`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, Time
until target vertex is populated (the target seeding transition rates). -/
theorem pathWeight_withSeeding (M : Model V) (s : V → ℝ≥0) :
    ∀ p : List V, M.target ∉ p.tail → (M.withSeeding s).pathWeight p = M.pathWeight p
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
      have hb : b ≠ M.target := fun hb => h (by simp [hb])
      have hrest : M.target ∉ (b :: rest).tail := fun hr => h (List.mem_cons_of_mem _ hr)
      simp only [pathWeight, M.tailWeight_withSeeding s (b :: rest) hrest]
      simp [withSeeding, hb]

/-- **Target weight under changed seeding rates.** For a model `M` whose type graph is acyclic
and whose root is not the target, and for seeding rates `s`, the total target weight of
`M.withSeeding s` (target seeding rates `ν(x, N) = s(x)`) is

$$\varphi_N = \sum_{x \to N} \Phi_x\, s(x),$$

the sum over the parents `x` of the target, with the growth amplitudes `Φ_x` of `M`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
equations (2)–(3), Materials and methods (`Φ_x`, and the immigration rate `Z_x(t) ν(x, N)` into
the target). -/
theorem totalWeight_withSeeding_target (M : Model V) [DecidableRel M.graph.Adj]
    (hG : M.graph.IsAcyclic) (hrt : M.root ≠ M.target) (s : V → ℝ≥0) :
    (M.withSeeding s).totalWeight M.target =
      ∑ x ∈ M.graph.parentsOf M.target, M.growthAmplitude x * s x := by
  have h := @totalWeight_eq_sum_parents V _ _ (M.withSeeding s)
    (inferInstanceAs (DecidableRel M.graph.Adj)) hG M.target hrt.symm
  rw [h]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Digraph.mem_parentsOf] at hx
  have htw : (M.withSeeding s).totalWeight x = M.totalWeight x := by
    unfold totalWeight
    refine Finset.sum_congr rfl fun q hq => ?_
    refine M.pathWeight_withSeeding s q fun hmem => ?_
    obtain ⟨hch, -, -, hl⟩ := mem_pathsBetween.mp hq
    exact hG _ (Relation.TransGen.tail'
      (reflTransGen_of_mem_of_getLast? hch (List.mem_of_mem_tail hmem) hl) hx)
  have hΦ : (M.withSeeding s).growthAmplitude x = M.growthAmplitude x := by
    unfold growthAmplitude
    rw [htw]
    rfl
  rw [hΦ]
  simp [withSeeding]

/-- **The centring diverges as the seeding rates vanish.** Let `M` be a model whose type graph is
acyclic, whose root is not the target and whose root fitness is positive, `λ > 0`. Let
`s_k → 0` be seeding rates such that the total target weight `φ_N` of `M.withSeeding s_k` is
positive for every `k`. Then the centring `μ` of `M.withSeeding s_k` tends to `∞`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Theorem 1 (`μ = (1/λ) log (λ² / (α φ_N))` as the target seeding rates tend to `0`). -/
theorem tendsto_centring_withSeeding (M : Model V) (hG : M.graph.IsAcyclic)
    (hrt : M.root ≠ M.target) (hlam : 0 < M.rootFitness) (s : ℕ → V → ℝ≥0)
    (hs : Tendsto s atTop (𝓝 0)) (hφ : ∀ k, 0 < (M.withSeeding (s k)).totalWeight M.target) :
    Tendsto (fun k => (M.withSeeding (s k)).centring) atTop atTop := by
  classical
  have hα : 0 < (M.birth M.root : ℝ) := by
    have h : M.rootFitness = (M.birth M.root : ℝ) - M.death M.root := rfl
    have := (M.death M.root).coe_nonneg
    linarith
  have hcont : Continuous fun σ : V → ℝ≥0 =>
      ∑ x ∈ M.graph.parentsOf M.target, M.growthAmplitude x * (σ x : ℝ) := by
    fun_prop
  have h0 : Tendsto (fun k => (M.withSeeding (s k)).totalWeight M.target) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hφ⟩
    have h := (hcont.tendsto 0).comp hs
    simp only [Pi.zero_apply, NNReal.coe_zero, mul_zero, Finset.sum_const_zero] at h
    refine h.congr fun k => ?_
    simp only [Function.comp_apply]
    exact (M.totalWeight_withSeeding_target hG hrt (s k)).symm
  have h1 : Tendsto (fun k => M.rootFitness ^ 2 /
      ((M.birth M.root : ℝ) * (M.withSeeding (s k)).totalWeight M.target)) atTop atTop := by
    have h2 := (tendsto_inv_nhdsGT_zero.comp h0).const_mul_atTop
      (by positivity : 0 < M.rootFitness ^ 2 / (M.birth M.root : ℝ))
    refine h2.congr fun k => ?_
    simp only [Function.comp_apply]
    ring
  exact (Real.tendsto_log_atTop.comp h1).atTop_div_const hlam

/-- **Initial population at time `0`.** For a model `M`, `z` initial root cells and a step
sequence `ω` whose clocks are all nonnegative and whose first clock is positive, the population
vector at time `0` is the initial population `z δ_{x,1}`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, General
framework (`Z_x(0) = z δ_{x,1}`). -/
theorem population_zero (M : Model V) (z : ℕ) {ω : ℕ → ((V → ℕ) → V → ℕ) × ℝ}
    (hE : ∀ j, 0 ≤ (ω j).2) (h0 : 0 < (ω 0).2) : M.population z ω 0 = M.initialState z := by
  have hq := EventJumpHold.holdRate_pos M.eventRate M.eventRate_nonneg
  have h₂ : (0 : ℝ) < JumpHold.jumpTime (EventJumpHold.holdRate M.eventRate)
      (M.initialState z) ω 1 := by
    simp only [JumpHold.jumpTime, sum_range_one, JumpHold.holdingTime]
    exact div_pos h0 (hq _)
  exact JumpHold.path_eq_ctmcJumpChain hq hE (k := 0) (by simp [JumpHold.jumpTime]) h₂

end Model

end

end

end Domains.Biology.CancerGenomics.TypeGraphHittingTime
