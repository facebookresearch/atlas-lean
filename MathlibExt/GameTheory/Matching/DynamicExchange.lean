/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Data.List.Zip

/-!
# Dynamic exchange pools and dynamically efficient mechanisms

The stochastic exchange model and the efficiency definition of Ünver's dynamic kidney exchange.
Compatibility is read as `Y ≤ X`: an object of type `Y` can serve an agent requiring type `X`.

## Main definitions

* `dynamicallyEfficient`: the efficiency predicate on admissible mechanisms, with its defining
  equivalence.

## Implementation notes

The definitions were stated in `WantedExt` with the efficiency predicate wanted; they keep their
namespace, so that every declaration keeps its full name and its page stays linked, and those
without a docstring there stay without one (`nolint docBlame`). The predicate is the right-hand
side of its defining equivalence.

## References

* M. U. Ünver, *Dynamic kidney exchange*, Review of Economic Studies 77 (2010), 372–414,
  §§2.1–2.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathlibExt.GameTheory.DynamicExchangeWanted

/-- Pair types record the agent's requirement first and her object's type second. -/
abbrev PairType (T : Type*) := T × T

@[nolint docBlame]
def reciprocal {T : Type*} (q : PairType T) : PairType T := (q.2, q.1)

/-- For all types `X`, `Y`, and `Z`, if `Y` and `Z` are each incomparable with `X`, then
`Y = Z`. Thus every type is incomparable with at most one other type. -/
def NearlyTotal (T : Type*) [PartialOrder T] : Prop :=
  ∀ X Y Z : T, (¬ X ≤ Y ∧ ¬ Y ≤ X) → (¬ X ≤ Z ∧ ¬ Z ≤ X) → Y = Z

@[nolint docBlame]
noncomputable def typeCount {T Ω : Type*} (pairType : ℕ → Ω → PairType T)
    (arrived : ℝ≥0 → Ω → Finset ℕ) (q : PairType T) (t : ℝ≥0) (ω : Ω) : ℕ := by
  classical
  exact ((arrived t ω).filter (fun i => pairType i ω = q)).card

/-- An arrival flow, for a measure `P` on the outcomes, pair-type probabilities `p` and an arrival
rate `rate`, indexes pairs by natural numbers in order of arrival, each pair carrying a separate
agent and her object. On every outcome the arrival times are strictly increasing, and for each time
the finite set `arrived` holds exactly the indices whose arrival time is at most that time. Arrival
times and pair types are measurable. Pair types are independent, the whole sequence of pair types is
independent of the whole sequence of arrival times, and for every index `i` and pair type `q` the
outcomes where pair `i` has type `q` have measure $p(q)$. Under `P` the number of arrivals by each
time is a Poisson process of rate `rate`, and for each pair type `q` the number of arrivals of type
`q` is a Poisson process of rate $p(q) \cdot \mathrm{rate}$. -/
structure ArrivalFlow (T Ω : Type*) [Fintype T] [MeasurableSpace T] [MeasurableSpace Ω]
    (P : Measure Ω) (p : PairType T → ℝ≥0) (rate : ℝ≥0) where
  arrival : ℕ → Ω → ℝ≥0
  pairType : ℕ → Ω → PairType T
  arrived : ℝ≥0 → Ω → Finset ℕ
  ordered : ∀ ω, StrictMono (fun i => arrival i ω)
  arrived_spec : ∀ t ω i, i ∈ arrived t ω ↔ arrival i ω ≤ t
  measurable_arrival : ∀ i, Measurable (arrival i)
  measurable_pairType : ∀ i, Measurable (pairType i)
  independent_types : iIndepFun pairType P
  independent_times : IndepFun (fun ω i => pairType i ω) (fun ω i => arrival i ω) P
  type_probability : ∀ i q, P {ω | pairType i ω = q} = (p q : ℝ≥0∞)
  total_poisson : IsPoissonProcess (fun t ω => (arrived t ω).card) rate P
  type_poisson : ∀ q, IsPoissonProcess (typeCount pairType arrived q) (p q * rate) P

attribute [nolint docBlame] ArrivalFlow.arrival ArrivalFlow.pairType ArrivalFlow.arrived

/-- The observation at a time `t` gives, for each index, the pair's arrival time and pair type
when it has arrived by `t`, and only that it has not arrived otherwise. -/
noncomputable def observation {T Ω : Type*} [Fintype T] [MeasurableSpace T]
    [MeasurableSpace Ω] {P : Measure Ω} {p : PairType T → ℝ≥0} {rate : ℝ≥0}
    (A : ArrivalFlow T Ω P p rate) (t : ℝ≥0) (ω : Ω) :
    ℕ → Unit ⊕ (ℝ≥0 × PairType T) := by
  classical
  exact fun i => if A.arrival i ω ≤ t then .inr (A.arrival i ω, A.pairType i ω) else .inl ()

@[nolint docBlame]
noncomputable abbrev history {T Ω : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSpace Ω]
    {P : Measure Ω} {p : PairType T → ℝ≥0} {rate : ℝ≥0}
    (A : ArrivalFlow T Ω P p rate) (t : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (observation A t) inferInstance

/-- An individually rational exchange has length at least two and no duplicate indices.
On every consecutive edge, including the last-to-first edge, the giver's object type is at
most the receiver's requirement type. Distinctness and length prohibit self-assignment. -/
def IsExchange {T : Type*} [PartialOrder T] (pairType : ℕ → PairType T)
    (cycle : List ℕ) : Prop :=
  2 ≤ cycle.length ∧ cycle.Nodup ∧
    ∀ edge ∈ cycle.zip (cycle.tail ++ cycle.take 1),
      (pairType edge.1).2 ≤ (pairType edge.2).1

@[nolint docBlame]
def IsMatching {T : Type*} [PartialOrder T] (pairType : ℕ → PairType T)
    (M : Finset (List ℕ)) : Prop :=
  (∀ cycle ∈ M, IsExchange pairType cycle) ∧
    ∀ cycle ∈ M, ∀ other ∈ M, cycle ≠ other → Disjoint cycle.toFinset other.toFinset

@[nolint docBlame]
def IsTwoWayMatching {T : Type*} [PartialOrder T] (pairType : ℕ → PairType T)
    (M : Finset (List ℕ)) : Prop :=
  IsMatching pairType M ∧ ∀ cycle ∈ M, cycle.length = 2

@[nolint docBlame]
def participants (M : Finset (List ℕ)) : Finset ℕ := M.biUnion List.toFinset

/-- Raw data consisting of `choice`, a finite set of index lists at each time and outcome,
and `matched`, a finite set of indices at each time and outcome. `IsAdmissible` imposes the
matching, pool, cumulative-departure, non-anticipation, and regularity conditions. -/
structure Mechanism (Ω : Type*) where
  choice : ℝ≥0 → Ω → Finset (List ℕ)
  matched : ℝ≥0 → Ω → Finset ℕ

attribute [nolint docBlame] Mechanism.choice Mechanism.matched

@[nolint docBlame]
noncomputable def poolBefore {T Ω : Type*} [Fintype T] [MeasurableSpace T]
    [MeasurableSpace Ω] {P : Measure Ω} {p : PairType T → ℝ≥0} {rate : ℝ≥0}
    (A : ArrivalFlow T Ω P p rate) (φ : Mechanism Ω) (t : ℝ≥0) (ω : Ω) : Finset ℕ := by
  classical
  exact (A.arrived t ω).filter (fun i => ¬ ∃ s < t, i ∈ participants (φ.choice s ω))

@[nolint docBlame]
def pool {T Ω : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSpace Ω]
    {P : Measure Ω} {p : PairType T → ℝ≥0} {rate : ℝ≥0}
    (A : ArrivalFlow T Ω P p rate) (φ : Mechanism Ω) (t : ℝ≥0) (ω : Ω) : Finset ℕ :=
  A.arrived t ω \ φ.matched t ω

@[nolint docBlame]
def matchedNow {Ω : Type*} (φ : Mechanism Ω) (t : ℝ≥0) (ω : Ω) : ℕ :=
  (participants (φ.choice t ω)).card

@[nolint docBlame]
noncomputable def futureIntegrand {Ω : Type*} (c ρ : ℝ) (φ : Mechanism Ω)
    (t : ℝ≥0) (ω : Ω) (τ : ℝ) : ℝ :=
  c * (((φ.matched τ.toNNReal ω).card : ℝ) - ((φ.matched t ω).card : ℝ)) *
    Real.exp (-ρ * (τ - t))

@[nolint docBlame]
noncomputable def discountedFutureIntegral {Ω : Type*} (c ρ : ℝ) (φ : Mechanism Ω)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ τ in Ioi (t : ℝ), futureIntegrand c ρ φ t ω τ

/-- The present and future exchange surplus of a mechanism at a time `t` and an outcome, for a
waiting cost `c` and a discount rate `ρ`, is $c m / \rho + \mathbb E[I \mid \mathcal F_t]$ at that
outcome. Here `m` is the number of indices taking part in the mechanism's choice at `t`;
$\mathcal F_t$ is the σ-algebra generated by the observation of the arrivals through `t` (their
arrival times and pair types); and `I` is the integral over $\tau > t$ of
$c\,(n(\tau) - n(t))\exp(-\rho(\tau - t))$, where $n(s)$ is the number of indices in the mechanism's
`matched` set at time `s`, the subtraction taken in the reals. The conditional expectation is of the
whole integral; the immediate term stays outside. -/
noncomputable def exchangeSurplus {T Ω : Type*} [Fintype T] [MeasurableSpace T]
    [MeasurableSpace Ω] {P : Measure Ω} {p : PairType T → ℝ≥0} {rate : ℝ≥0}
    (A : ArrivalFlow T Ω P p rate) (c ρ : ℝ) (φ : Mechanism Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  c * matchedNow φ t ω / ρ + P[discountedFutureIntegral c ρ φ t | history A t] ω

/-- A mechanism is admissible, for an arrival flow, a waiting cost `c` and a discount rate `ρ`, when
the nine conditions below hold. Here $\mathcal F_t$ is the σ-algebra generated by the observation of
the arrivals through time `t`, $n(s)$ is the number of indices in the mechanism's `matched` set at
time `s`, and integrability is under the arrival flow's measure.
1. At every time and outcome, its choice is a matching: a finite set of individually rational
exchanges (see `IsExchange`), any two distinct ones sharing no index.
2. Every index taking part in its choice at a time `t` has arrived by `t` and takes part in none of
its choices at earlier times.
3. An index is in its `matched` set at time `t` exactly when it takes part in its choice at some
time at most `t`.
4. Two outcomes with the same observation through `t` get the same choice at `t`.
5. Each $\mathcal F_t$ lies within the ambient σ-algebra.
6. For each `t` and each list of indices, the event that the list is one of the exchanges chosen at
`t` is in $\mathcal F_t$.
7. For each `t` and each index, the event that the index is in the `matched` set at `t` is in
$\mathcal F_t$.
8. For each `t`, $n(t)$, as a real number, is integrable.
9. For each `t`, the integral over $\tau > t$ of $c\,(n(\tau) - n(t))\exp(-\rho(\tau - t))$ is
integrable as a function of the outcome. -/
def IsAdmissible {T Ω : Type*} [Fintype T] [PartialOrder T] [MeasurableSpace T]
    [MeasurableSpace Ω] {P : Measure Ω} {p : PairType T → ℝ≥0} {rate : ℝ≥0}
    (A : ArrivalFlow T Ω P p rate) (c ρ : ℝ) (φ : Mechanism Ω) : Prop :=
  (∀ t ω, IsMatching (fun i => A.pairType i ω) (φ.choice t ω)) ∧
  (∀ t ω, participants (φ.choice t ω) ⊆ poolBefore A φ t ω) ∧
  (∀ t ω i, i ∈ φ.matched t ω ↔ ∃ s ≤ t, i ∈ participants (φ.choice s ω)) ∧
  (∀ t ω ω', observation A t ω = observation A t ω' → φ.choice t ω = φ.choice t ω') ∧
  (∀ t, history A t ≤ ‹MeasurableSpace Ω›) ∧
  (∀ t cycle, MeasurableSet[history A t] {ω | cycle ∈ φ.choice t ω}) ∧
  (∀ t i, MeasurableSet[history A t] {ω | i ∈ φ.matched t ω}) ∧
  (∀ t, Integrable (fun ω => ((φ.matched t ω).card : ℝ)) P) ∧
  ∀ t, Integrable (discountedFutureIntegral c ρ φ t) P

/-- Two mechanisms have the same past at a time `t` on an outcome when, on that outcome, they
make the same choice at every time before `t`. Their choices at `t` and later may differ. -/
def SamePast {Ω : Type*} (φ ψ : Mechanism Ω) (t : ℝ≥0) (ω : Ω) : Prop :=
  ∀ s < t, φ.choice s ω = ψ.choice s ω

/-- **Dynamic exchange pools and dynamically efficient mechanisms.** The wanted data are
the efficiency predicate on admissible mechanisms: at every nonnegative time it maximizes
present and future exchange surplus against every admissible continuation agreeing with
the actual past choices. This records a definition, not existence of an optimizer.

The model includes finite nonempty partially ordered compatibility types, at most one
incomparable type per type, positive Poisson rate, normalized nonnegative pair-type
probabilities, and individually rational disjoint exchange cycles.
Independent identically distributed marks independent of arrival times and non-anticipating
mechanisms are refinements adopted by the page. Pair identifiers index separate agents and
their own objects; compatibility alone never permits self-assignment.

We use regular locally finite ordered arrival paths and explicitly require measurable
decisions, integrable cumulative counts, and integrable discounted future path integrals.
The future term is one conditional expectation of the entire integral; its input's
integrability is required rather than inferred from integrability of conditional expectation.
Conditional expectations, and hence the maximizing inequalities, are interpreted almost
surely for each fixed time. Alternatives share the actual past, so they face the same pool
before the current decision. These regularity conventions make
the surplus meaningful and do not assert existence of an efficient mechanism.

The predicate does not use the nonemptiness of the types, their nearly total order, measurable
singletons, the normalization of the pair-type probabilities, that `P` is a probability measure,
or the positivity of the rate, of `c` and of `ρ`, which the statement keeps from the page.

Source: M. Utku Ünver, “Dynamic kidney exchange”, Review of Economic Studies 77 (2010),
372–414, §§2.1–2.3 and equations (1)–(6). https://doi.org/10.1111/j.1467-937X.2009.00575.x -/
def dynamicallyEfficient
    (T Ω : Type*) [Fintype T] [_hT : Nonempty T] [PartialOrder T]
    [MeasurableSpace T] [_hS : MeasurableSingletonClass T] [MeasurableSpace Ω]
    (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (_hcompatibility : NearlyTotal T) (p : PairType T → ℝ≥0)
    (_hp : ∑ q, p q = 1) (rate : ℝ≥0) (_hRate : 0 < rate)
    (A : ArrivalFlow T Ω P p rate) (c ρ : ℝ) (_hc : 0 < c) (_hρ : 0 < ρ) :
    {efficient : Mechanism Ω → Prop // ∀ φ, efficient φ ↔
      IsAdmissible A c ρ φ ∧ ∀ ψ, IsAdmissible A c ρ ψ →
        ∀ t : ℝ≥0, ∀ᵐ ω ∂P, SamePast φ ψ t ω →
          exchangeSurplus A c ρ ψ t ω ≤ exchangeSurplus A c ρ φ t ω} :=
  ⟨fun φ => IsAdmissible A c ρ φ ∧ ∀ ψ, IsAdmissible A c ρ ψ →
      ∀ t : ℝ≥0, ∀ᵐ ω ∂P, SamePast φ ψ t ω →
        exchangeSurplus A c ρ ψ t ω ≤ exchangeSurplus A c ρ φ t ω,
    fun _ => Iff.rfl⟩

end MathlibExt.GameTheory.DynamicExchangeWanted
