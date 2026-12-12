/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Pair closures for the non-Markovian SIR epidemic on a network

Each node of a finite graph is susceptible `S`, infected `I` or recovered `R`. An infected node
has an infectious period of random duration `T`, i.i.d. over the nodes, and during it contacts
each neighbour at the points of a Poisson process of rate `τ`; a contacted susceptible neighbour
becomes infected, and at the end of its infectious period a node recovers and is immune. The
infectious periods and the Poisson processes of different nodes, and those of the same node
towards different neighbours, are independent.

## The model

The state of the epidemic is a function of independent random elements: the infectious periods
`T_i` (law `μ` on `[0, ∞]`; the source's periods are finite, and `μ` may also charge `∞`) and,
for each directed edge `i → j`, the delay `E_{ij}` from the infection of `i` to its first contact
with `j` (exponential of rate `τ`, the first point of the Poisson process). The infection of `j` by
`i` is *open* when `E_{ij} ≤ T_i` and `j` is not initially recovered: later contacts only reach a
node that is no longer susceptible. A node infected at
time `σ_i` therefore infects `j` at `σ_i + E_{ij}` if the edge is open, and the infection time of
`j` is the shortest-path distance, with the delays as lengths of open edges, from the set of
initially infected nodes (`0` for an initially infected node, `⊤` if `j` is never infected).
A node is susceptible before its infection time, infectious from it until the end of its
infectious period (the last instant included) and recovered afterwards, as in the source.

* `State`, `stateAt x₀ ω t`: the states `S`, `I`, `R`, and the state of every node at time `t` for
  the initial state `x₀` and the random elements `ω`;
* `law`, `pTriple`, `pPair`, `pSingle`: the law of the random elements and the exact probabilities
  `p(ABC)`, `p_{ij}(AB)`, `p_i(A)` of the states of nodes at time `t`;
* `openClosure`, `kirkwoodClosure`, `oneStepClosure`, `IsMaxEntropy`: the unclustered closure
  `p_o`, the Kirkwood closure `p_κ`, the one-step iterative-scaling closure `p_ρ`, and the
  maximum-entropy closure `p_μ` (as the maximum-entropy distribution with given marginals).

## References

* L. Pellis, T. House and M. J. Keeling, *Exact and approximate moment closures for
  non-Markovian network epidemics*, Journal of Theoretical Biology 382 (2015) 160–177,
  doi:10.1016/j.jtbi.2015.04.039 (arXiv:1505.03354v1), Sections 2 and 3.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Domains.Biology.Epidemiology.PairClosureSIR

/-- **The states of a node**: susceptible, infected (infectious) and recovered. -/
inductive State
  | S
  | I
  | R
  deriving DecidableEq

instance : Fintype State :=
  ⟨{State.S, State.I, State.R}, fun x => by cases x <;> simp⟩

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The random elements of the SIR epidemic on `G`**: the infectious periods `T_i` of the nodes
and the delays `E_d` from the infection of the tail of a dart `d = (i, j)` to the first contact of
`i` with `j`. -/
abbrev Randomness := (V → ℝ≥0∞) × (G.Dart → ℝ≥0∞)

/-- **The law of the random elements**: the infectious periods are i.i.d. with law `μ` (on `[0, ∞]`,
so infinite periods, which the source does not consider, are allowed), the delays are independent
and exponential of rate `τ`, and the two families are independent. It is a probability measure for
`0 < τ` and a probability measure `μ`, and is `0` for `τ ≤ 0` (a rate `τ = 0` is not modelled). -/
noncomputable def law (μ : Measure ℝ≥0∞) (τ : ℝ) : Measure (Randomness G) :=
  (Measure.pi fun _ : V => μ).prod
    (Measure.pi fun _ : G.Dart => (ProbabilityTheory.expMeasure τ).map ENNReal.ofReal)

variable {G}

/-- The length of a dart `d = (i, j)` for the infection times: the delay `E_d` if the infection of
`j` by `i` is possible (`j` is not initially recovered and the first contact of `i` with `j`
happens during the infectious period of `i`), and `⊤` otherwise. -/
noncomputable def dartLength (x₀ : V → State) (ω : Randomness G) (d : G.Dart) : ℝ≥0∞ :=
  open Classical in
  if x₀ d.snd ≠ State.R ∧ ω.2 d ≤ ω.1 d.fst then ω.2 d else ⊤

/-- **The infection time** of `j`: the infimum, over the walks from an initially infected node to
`j`, of the sum of the dart lengths along the walk (`0` for an initially infected node, `⊤` if `j`
is never infected). -/
noncomputable def infectionTime (x₀ : V → State) (ω : Randomness G) (j : V) : ℝ≥0∞ :=
  ⨅ (i : V) (_ : x₀ i = State.I) (w : G.Walk i j), (w.darts.map (dartLength x₀ ω)).sum

/-- **The state of node `j` at time `t`** for the initial state `x₀`: initially recovered nodes
stay recovered; otherwise `j` is susceptible before its infection time, infectious from it to the
end of its infectious period (included), and recovered afterwards. -/
noncomputable def stateAt (x₀ : V → State) (ω : Randomness G) (t : ℝ≥0) (j : V) : State :=
  open Classical in
  if x₀ j = State.R then State.R
  else if (t : ℝ≥0∞) < infectionTime x₀ ω j then State.S
  else if (t : ℝ≥0∞) ≤ infectionTime x₀ ω j + ω.1 j then State.I
  else State.R

variable (G) in
/-- **The exact probability** `p(ABC)(t)` that the nodes `i`, `j`, `k` are in the states `a`, `b`,
`c` at time `t`, for the initial state `x₀`, infectious periods of law `μ` and contact rate `τ`
(a probability for `0 < τ` and a probability measure `μ`). -/
noncomputable def pTriple (μ : Measure ℝ≥0∞) (τ : ℝ)
    (x₀ : V → State) (t : ℝ≥0) (i j k : V) (a b c : State) : ℝ :=
  (law G μ τ {ω | stateAt x₀ ω t i = a ∧ stateAt x₀ ω t j = b ∧ stateAt x₀ ω t k = c}).toReal

variable (G) in
/-- **The exact pair marginal** `p_{ij}(AB)(t)`. -/
noncomputable def pPair (μ : Measure ℝ≥0∞) (τ : ℝ)
    (x₀ : V → State) (t : ℝ≥0) (i j : V) (a b : State) : ℝ :=
  (law G μ τ {ω | stateAt x₀ ω t i = a ∧ stateAt x₀ ω t j = b}).toReal

variable (G) in
/-- **The exact single-node marginal** `p_i(A)(t)`. -/
noncomputable def pSingle (μ : Measure ℝ≥0∞) (τ : ℝ)
    (x₀ : V → State) (t : ℝ≥0) (i : V) (a : State) : ℝ :=
  (law G μ τ {ω | stateAt x₀ ω t i = a}).toReal

/-- **The unclustered closure** `p_o(ABC) = p_{12}(AB) p_{23}(BC) / p_2(B)` of an open triplet with
centre `2` (a ratio with vanishing denominator is `0`). -/
noncomputable def openClosure (p₁₂ p₂₃ : State → State → ℝ) (p₂ : State → ℝ) (a b c : State) : ℝ :=
  p₁₂ a b * p₂₃ b c / p₂ b

/-- **The Kirkwood closure** `p_κ(ABC) = p_{12}(AB) p_{23}(BC) p_{13}(AC) / (p_1(A) p_2(B) p_3(C))`
of a closed triangle (a ratio with vanishing denominator is `0`, the source's convention). -/
noncomputable def kirkwoodClosure (p₁₂ p₂₃ p₁₃ : State → State → ℝ) (p₁ p₂ p₃ : State → ℝ)
    (a b c : State) : ℝ :=
  p₁₂ a b * p₂₃ b c * p₁₃ a c / (p₁ a * p₂ b * p₃ c)

/-- **The one-step iterative-scaling closure** of a closed triangle,
`p_ρ(ABC) = p_{12}(AB) p_{23}(BC) p_{13}(AC) / (p_2(B) ∑_b p_{12}(Ab) p_{23}(bC) / p_2(b))`: the
first full cycle of iterative scaling on the pairs `{1, 2}`, `{2, 3}`, `{1, 3}` from the uniform
distribution (a ratio with vanishing denominator is `0`, the source's convention). -/
noncomputable def oneStepClosure (p₁₂ p₂₃ p₁₃ : State → State → ℝ) (p₂ : State → ℝ)
    (a b c : State) : ℝ :=
  p₁₂ a b * p₂₃ b c * p₁₃ a c / (p₂ b * ∑ b', p₁₂ a b' * p₂₃ b' c / p₂ b')

/-- **The Shannon entropy** `-∑ q ln q` of a function on the states of three nodes. -/
noncomputable def entropy (q : State → State → State → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, Real.negMulLog (q a b c)

/-- **`q` has the given marginals**: it is a probability vector on the states of three nodes whose
single-node and pair marginals are `p₁, p₂, p₃` and `p₁₂, p₂₃, p₁₃`. -/
def HasMarginals (p₁₂ p₂₃ p₁₃ : State → State → ℝ) (p₁ p₂ p₃ : State → ℝ)
    (q : State → State → State → ℝ) : Prop :=
  (∀ a b c, 0 ≤ q a b c) ∧ ∑ a, ∑ b, ∑ c, q a b c = 1 ∧
    (∀ a, ∑ b, ∑ c, q a b c = p₁ a) ∧ (∀ b, ∑ a, ∑ c, q a b c = p₂ b) ∧
    (∀ c, ∑ a, ∑ b, q a b c = p₃ c) ∧ (∀ a b, ∑ c, q a b c = p₁₂ a b) ∧
    (∀ b c, ∑ a, q a b c = p₂₃ b c) ∧ (∀ a c, ∑ b, q a b c = p₁₃ a c)

/-- **The maximum-entropy closure `p_μ`**: `q` is a distribution with the given single-node and
pair marginals that has the greatest entropy among all such distributions. (The source, following
Rogers (2011), notes that it is of product form `q₁₂(AB) q₂₃(BC) q₃₁(CA)` and unique when the
marginals are consistent; neither is proved here.)

Source: L. Pellis, T. House and M. J. Keeling, "Exact and approximate moment closures for
non-Markovian network epidemics", arXiv:1505.03354v1, Section 3; published in Journal of
Theoretical Biology 382 (2015) 160–177 (doi:10.1016/j.jtbi.2015.04.039). -/
def IsMaxEntropy (p₁₂ p₂₃ p₁₃ : State → State → ℝ) (p₁ p₂ p₃ : State → ℝ)
    (q : State → State → State → ℝ) : Prop :=
  HasMarginals p₁₂ p₂₃ p₁₃ p₁ p₂ p₃ q ∧
    ∀ q', HasMarginals p₁₂ p₂₃ p₁₃ p₁ p₂ p₃ q' → entropy q' ≤ entropy q

end Domains.Biology.Epidemiology.PairClosureSIR
