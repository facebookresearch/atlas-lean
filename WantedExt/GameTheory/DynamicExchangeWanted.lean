/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Data.List.Zip

/-!
# Wanted: dynamic exchange pools and dynamically efficient mechanisms

The stochastic exchange model and the efficiency definition of Ünver's dynamic kidney exchange.
Compatibility is read as `Y ≤ X`: an object of type `Y` can serve an agent requiring type `X`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathlibExt.GameTheory.DynamicExchangeWanted

/-- Pair types record the agent's requirement first and her object's type second. -/
abbrev PairType (T : Type*) := T × T

def reciprocal {T : Type*} (q : PairType T) : PairType T := (q.2, q.1)

/-- For all types `X`, `Y`, and `Z`, if `Y` and `Z` are each incomparable with `X`, then
`Y = Z`. Thus every type is incomparable with at most one other type. -/
def NearlyTotal (T : Type*) [PartialOrder T] : Prop :=
  ∀ X Y Z : T, (¬ X ≤ Y ∧ ¬ Y ≤ X) → (¬ X ≤ Z ∧ ¬ Z ≤ X) → Y = Z

noncomputable def typeCount {T Ω : Type*} (pairType : ℕ → Ω → PairType T)
    (arrived : ℝ≥0 → Ω → Finset ℕ) (q : PairType T) (t : ℝ≥0) (ω : Ω) : ℕ := by
  classical
  exact ((arrived t ω).filter (fun i => pairType i ω = q)).card

/-- Pair identifiers are natural-number arrival indices, each carrying a separate agent and
her object. Arrival times are strictly increasing on every path; `arrived t ω` is finite and
contains exactly the indices whose arrival time is at most `t`, giving local finiteness.
Arrival times and pair types are measurable. Pair types are independent, their entire vector
is independent of the arrival-time vector, and `P {ω | pairType i ω = q} = p q` for every `i`
and `q`. The total arrival count is a Poisson process of rate `rate`, and the count of each
pair type `q` is a Poisson process of rate `p q * rate`. -/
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

/-- An observation reveals exactly the arrivals through `t`, including their times and types. -/
noncomputable def observation {T Ω : Type*} [Fintype T] [MeasurableSpace T]
    [MeasurableSpace Ω] {P : Measure Ω} {p : PairType T → ℝ≥0} {rate : ℝ≥0}
    (A : ArrivalFlow T Ω P p rate) (t : ℝ≥0) (ω : Ω) :
    ℕ → Unit ⊕ (ℝ≥0 × PairType T) := by
  classical
  exact fun i => if A.arrival i ω ≤ t then .inr (A.arrival i ω, A.pairType i ω) else .inl ()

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

def IsMatching {T : Type*} [PartialOrder T] (pairType : ℕ → PairType T)
    (M : Finset (List ℕ)) : Prop :=
  (∀ cycle ∈ M, IsExchange pairType cycle) ∧
    ∀ cycle ∈ M, ∀ other ∈ M, cycle ≠ other → Disjoint cycle.toFinset other.toFinset

def IsTwoWayMatching {T : Type*} [PartialOrder T] (pairType : ℕ → PairType T)
    (M : Finset (List ℕ)) : Prop :=
  IsMatching pairType M ∧ ∀ cycle ∈ M, cycle.length = 2

def participants (M : Finset (List ℕ)) : Finset ℕ := M.biUnion List.toFinset

/-- Raw data consisting of `choice`, a finite set of index lists at each time and outcome,
and `matched`, a finite set of indices at each time and outcome. `IsAdmissible` imposes the
matching, pool, cumulative-departure, non-anticipation, and regularity conditions. -/
structure Mechanism (Ω : Type*) where
  choice : ℝ≥0 → Ω → Finset (List ℕ)
  matched : ℝ≥0 → Ω → Finset ℕ

noncomputable def poolBefore {T Ω : Type*} [Fintype T] [MeasurableSpace T]
    [MeasurableSpace Ω] {P : Measure Ω} {p : PairType T → ℝ≥0} {rate : ℝ≥0}
    (A : ArrivalFlow T Ω P p rate) (φ : Mechanism Ω) (t : ℝ≥0) (ω : Ω) : Finset ℕ := by
  classical
  exact (A.arrived t ω).filter (fun i => ¬ ∃ s < t, i ∈ participants (φ.choice s ω))

def pool {T Ω : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSpace Ω]
    {P : Measure Ω} {p : PairType T → ℝ≥0} {rate : ℝ≥0}
    (A : ArrivalFlow T Ω P p rate) (φ : Mechanism Ω) (t : ℝ≥0) (ω : Ω) : Finset ℕ :=
  A.arrived t ω \ φ.matched t ω

def matchedNow {Ω : Type*} (φ : Mechanism Ω) (t : ℝ≥0) (ω : Ω) : ℕ :=
  (participants (φ.choice t ω)).card

noncomputable def futureIntegrand {Ω : Type*} (c ρ : ℝ) (φ : Mechanism Ω)
    (t : ℝ≥0) (ω : Ω) (τ : ℝ) : ℝ :=
  c * (((φ.matched τ.toNNReal ω).card : ℝ) - ((φ.matched t ω).card : ℝ)) *
    Real.exp (-ρ * (τ - t))

noncomputable def discountedFutureIntegral {Ω : Type*} (c ρ : ℝ) (φ : Mechanism Ω)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ τ in Ioi (t : ℝ), futureIntegrand c ρ φ t ω τ

/-- Present and future exchange surplus is
`c * matchedNow φ t ω / ρ + E[∫ τ in (t, ∞), c * (|matched τ| - |matched t|) *
exp (-ρ * (τ - t)) | history A t](ω)`, with real-valued count subtraction.
The immediate contribution remains outside the conditional expectation. There is one
conditional expectation of the entire discounted path integral, interpreted almost surely
at each fixed `t`. Under suitable joint measurability and product integrability hypotheses,
conditional Fubini identifies this with the source's integral of conditional expectations. -/
noncomputable def exchangeSurplus {T Ω : Type*} [Fintype T] [MeasurableSpace T]
    [MeasurableSpace Ω] {P : Measure Ω} {p : PairType T → ℝ≥0} {rate : ℝ≥0}
    (A : ArrivalFlow T Ω P p rate) (c ρ : ℝ) (φ : Mechanism Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  c * matchedNow φ t ω / ρ + P[discountedFutureIntegral c ρ φ t | history A t] ω

/-- Admissibility consists of nine conditions:
1. Every choice is an individually rational matching.
2. Its participants belong to `poolBefore`, excluding departures strictly before the decision.
3. An index belongs to `matched t ω` exactly when it participates in a choice at some `s ≤ t`.
4. Equal observations through `t` imply equal choices at `t`.
5. Each `history A t` is a sub-σ-algebra of the ambient measurable space.
6. Each cycle-membership event for `choice t` is measurable in `history A t`.
7. Each index-membership event for `matched t` is measurable in `history A t`.
8. The real-valued cumulative matched count is integrable at each time.
9. The entire discounted future path integral is integrable as a function of the outcome
at each time, so its conditional expectation has its usual meaning. -/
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

/-- At the outcome `ω`, the choices agree at every `s < t`:
`∀ s < t, φ.choice s ω = ψ.choice s ω`. Time `t` and all future decisions remain free. -/
def SamePast {Ω : Type*} (φ ψ : Mechanism Ω) (t : ℝ≥0) (ω : Ω) : Prop :=
  ∀ s < t, φ.choice s ω = ψ.choice s ω

/-- **Dynamic exchange pools and dynamically efficient mechanisms.** The wanted data are
the efficiency predicate on admissible mechanisms: at every nonnegative time it maximizes
present and future exchange surplus against every admissible continuation agreeing with
the actual past choices. This records a definition, not existence of an optimizer.

The model includes finite nonempty partially ordered compatibility types, at most one
incomparable type per type, positive Poisson rate, normalized nonnegative pair-type
probabilities, individually rational disjoint exchange cycles, and the two-way subclass.
Independent identically distributed marks independent of arrival times and non-anticipating
mechanisms are refinements adopted by the page. Pair identifiers index separate agents and
their own objects; compatibility alone never permits self-assignment.

We use regular locally finite ordered arrival paths and explicitly require measurable
decisions, integrable cumulative counts, and integrable discounted future path integrals.
The future term is one conditional expectation of the entire integral; its input's
integrability is required rather than inferred from integrability of conditional expectation.
Conditional expectations, and hence the maximizing inequalities, are interpreted almost
surely for each fixed time. Alternatives share the actual past, so they face the same pool
before the current decision. Conditional Fubini recovers the source's formula under suitable
joint measurability and product integrability hypotheses. These regularity conventions make
the surplus meaningful and do not assert existence of an efficient mechanism.

Source: M. Utku Ünver, “Dynamic kidney exchange”, Review of Economic Studies 77 (2010),
372–414, §§2.1–2.3, equations (1)–(6), and the definition of two-way matchings at the start
of §3. https://doi.org/10.1111/j.1467-937X.2009.00575.x -/
def_wanted dynamicallyEfficient
    (T Ω : Type*) [Fintype T] [Nonempty T] [PartialOrder T]
    [MeasurableSpace T] [MeasurableSingletonClass T] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hcompatibility : NearlyTotal T) (p : PairType T → ℝ≥0)
    (hp : ∑ q, p q = 1) (rate : ℝ≥0) (hRate : 0 < rate)
    (A : ArrivalFlow T Ω P p rate) (c ρ : ℝ) (hc : 0 < c) (hρ : 0 < ρ) :
    {efficient : Mechanism Ω → Prop // ∀ φ, efficient φ ↔
      IsAdmissible A c ρ φ ∧ ∀ ψ, IsAdmissible A c ρ ψ →
        ∀ t : ℝ≥0, ∀ᵐ ω ∂P, SamePast φ ψ t ω →
          exchangeSurplus A c ρ ψ t ω ≤ exchangeSurplus A c ρ φ t ω}

end MathlibExt.GameTheory.DynamicExchangeWanted
