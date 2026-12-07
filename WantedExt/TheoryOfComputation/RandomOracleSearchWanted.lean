/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.TheoryOfComputation.SearchProblemsWanted
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Computability.Partrec
public import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

@[expose] public section

set_option autoImplicit false

namespace Cslib.RandomOracleSearchWanted

open MeasureTheory
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Classes

/-- A Boolean oracle on all finite bitstrings. -/
abbrev Oracle := List Bool → Bool

/-- A family of search relations indexed by the oracle. -/
abbrev OracleSearchRel := Oracle → Cslib.SearchProblemsWanted.SearchRel

/-- Independent fair bits, with one coordinate for each oracle query. -/
noncomputable def randomOracle : Measure Oracle :=
  Measure.infinitePi fun _ : List Bool =>
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

/-- An independent infinite tape of private fair coins. -/
noncomputable def randomCoins : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ =>
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

/-- Classical queries reveal one answer at a time and retain their transcript. -/
def runQueries {α β : Type}
    (next : α × List (List Bool × Bool) → List Bool)
    (finish : α × List (List Bool × Bool) → β) (H : Oracle) (input : α) :
    ℕ → List (List Bool × Bool) → β
  | 0, history => finish (input, history)
  | q + 1, history =>
    let query := next (input, history)
    runQueries next finish H input q (history ++ [(query, H query)])

/-- One uniform oracle verifier, with polynomial query count, query length and witness length.
Verifier time is measured in the encoded length of the pair `(x, w)`. -/
def IsNPOracleSearch (R : OracleSearchRel) : Prop :=
  ∃ witnessBound queryBound lengthBound : Polynomial ℕ,
    ∃ next : List Bool × List (List Bool × Bool) → List Bool,
    ∃ finish : List Bool × List (List Bool × Bool) → Bool,
      IsPolyTime next ∧ IsPolyTime finish ∧
      (∀ input history, history.length ≤ queryBound.eval input.length →
        (next (input, history)).length ≤ lengthBound.eval input.length) ∧
      (∀ H x w, R H x w = true → w.length ≤ witnessBound.eval x.length) ∧
      ∀ H x w,
        R H x w = runQueries next finish H (bitEncode (x, w))
          (queryBound.eval (bitEncode (x, w)).length) []

/-- Halt with a witness or failure, take an internal step, query the oracle, or read a private
coin. The last two actions carry a bitstring and a coin-tape position, respectively. -/
abbrev ClassicalAction := Option (List Bool) ⊕ Option (List Bool ⊕ ℕ)

/-- A uniform randomized classical program with a polynomial query budget. Its computable
transition reads the input, its finite state and the last answer, and returns an action and
a new finite state. Computation and private coin usage have no time or length bound. -/
structure ClassicalAlgorithm where
  queryBound : Polynomial ℕ
  step : List Bool × List Bool × Bool → ClassicalAction × List Bool
  step_computable : Computable step

/-- Finite runs count oracle queries alone. Taking the union over all fuels below allows
arbitrary running time and coin usage, and assigns no success to a nonhalting run. -/
def classicalRun (A : ClassicalAlgorithm) (H : Oracle) (coins : ℕ → Bool)
    (x : List Bool) : ℕ → List Bool → Bool → ℕ → Option (List Bool)
  | 0, _, _, _ => none
  | fuel + 1, state, answer, queries =>
    let result := A.step (x, state, answer)
    match result.1 with
    | .inl output => output
    | .inr none => classicalRun A H coins x fuel result.2 false queries
    | .inr (some (.inl query)) =>
      if queries < A.queryBound.eval x.length then
        classicalRun A H coins x fuel result.2 (H query) (queries + 1)
      else none
    | .inr (some (.inr position)) =>
      classicalRun A H coins x fuel result.2 (coins position) queries

/-- Classical success uses the same sampled oracle in the algorithm and the relation. -/
noncomputable def classicalSuccess (R : OracleSearchRel) (A : ClassicalAlgorithm)
    (x : List Bool) : ℝ :=
  ((randomOracle.prod randomCoins) {pair |
    ∃ fuel w, classicalRun A pair.1 pair.2 x fuel [] false 0 = some w ∧
      R pair.1 x w = true}).toReal

/-- A query gate has a length register, a padded address register and a target qubit. -/
abbrev QueryGate := List ℕ × List ℕ × ℕ

/-- Ordinary gates use the gate model of `BQP`; query gates supply superposition access. -/
abbrev QuantumInstruction := QGate ⊕ QueryGate

instance : BitstringEncoding QuantumInstruction where
  encode
    | .inl g => false :: bitEncode g
    | .inr g => true :: bitEncode g
  decode
    | false :: bits => (bitDecode bits).map Sum.inl
    | true :: bits => (bitDecode bits).map Sum.inr
    | [] => none
  decode_encode g := by cases g <;> simp

/-- Read an ordered register from a computational basis index, least significant bit first. -/
def readRegister (s : ℕ) (positions : List ℕ) : List Bool :=
  positions.map fun k => decide (qBit k s = 1)

/-- Query registers exclude the target, so toggling it leaves the address unchanged. -/
def QueryGateWellFormed (N : ℕ) (g : QueryGate) : Prop :=
  g.2.2 < N ∧ g.2.2 ∉ g.1 ++ g.2.1 ∧
    (g.1 ++ g.2.1).Nodup ∧ ∀ k ∈ g.1 ++ g.2.1, k < N

/-- The oracle acts linearly on amplitudes by the basis permutation
`|length, address, b⟩ ↦ |length, address, b XOR H(address.take length)⟩`.
An out-of-range length leaves the basis state unchanged. -/
def applyQueryGate (N : ℕ) (H : Oracle) (g : QueryGate)
    (ψ : Fin (2 ^ N) → ℂ) : Fin (2 ^ N) → ℂ :=
  fun s =>
    let len := qNumOf (readRegister s.val g.1)
    let answer := len ≤ g.2.1.length && H ((readRegister s.val g.2.1).take len)
    ψ ⟨(Nat.xor s.val (if answer then 2 ^ g.2.2 else 0)) % 2 ^ N,
      Nat.mod_lt _ (by positivity)⟩

/-- Evolve a state using ordinary unitary gates and coherent oracle queries. -/
def applyOracleCircuit (N : ℕ) (H : Oracle) (gates : List QuantumInstruction)
    (ψ : Fin (2 ^ N) → ℂ) : Fin (2 ^ N) → ℂ :=
  gates.foldl (fun state g => match g with
    | .inl gate => applyGate N gate state
    | .inr gate => applyQueryGate N H gate state) ψ

/-- A single polynomial-time generated oracle circuit family, initialized as in `BQP`, with
polynomial-time classical decoding of the measured basis state to a witness or failure. -/
structure QuantumAlgorithm where
  ancillas : Polynomial ℕ
  sizeBound : Polynomial ℕ
  gates : List Bool → List QuantumInstruction
  decode : List Bool × List Bool → Option (List Bool)
  gates_polyTime : IsPolyTime gates
  decode_polyTime : IsPolyTime decode
  size_le : ∀ x, (gates x).length ≤ sizeBound.eval x.length
  wellFormed : ∀ x, ∀ g ∈ gates x, match g with
    | .inl gate => QGateWellFormed (x.length + ancillas.eval x.length) gate
    | .inr gate => QueryGateWellFormed (x.length + ancillas.eval x.length) gate

/-- Born-rule probability of measuring a basis state whose decoded output is accepted. -/
noncomputable def quantumSuccessGivenOracle (R : OracleSearchRel) (A : QuantumAlgorithm)
    (H : Oracle) (x : List Bool) : ℝ :=
  let N := x.length + A.ancillas.eval x.length
  let ψ := applyOracleCircuit N H (A.gates x) (bqpInitState x (A.ancillas.eval x.length))
  ∑ s : Fin (2 ^ N),
    if ∃ w, A.decode (x, readRegister s.val (List.range N)) = some w ∧ R H x w = true
    then (starRingEnd ℂ (ψ s) * ψ s).re else 0

/-- Quantum success averages measurement randomness and the shared infinite random oracle. -/
noncomputable def quantumSuccess (R : OracleSearchRel) (A : QuantumAlgorithm)
    (x : List Bool) : ℝ :=
  ∫ H, quantumSuccessGivenOracle R A H x ∂randomOracle

/-- Specifications of NP search and its quantumly easy and classically hard subclasses.
The negligible bound may depend on the classical algorithm, but is uniform over inputs of
each length. Membership in NP supplies finite oracle dependence and hence measurable success
events. Classical computation can run for arbitrarily many steps and read arbitrarily many
private coins; only oracle queries are bounded. -/
structure RandomOracleSearchClasses where
  npSearch : Set OracleSearchRel
  quantumlyEasy : Set OracleSearchRel
  classicallyHard : Set OracleSearchRel
  npSearch_iff : ∀ R, R ∈ npSearch ↔ IsNPOracleSearch R
  quantumlyEasy_iff : ∀ R, R ∈ quantumlyEasy ↔
    IsNPOracleSearch R ∧ ∃ A : QuantumAlgorithm, ∀ x, 2 / 3 ≤ quantumSuccess R A x
  classicallyHard_iff : ∀ R, R ∈ classicallyHard ↔
    IsNPOracleSearch R ∧ ∀ A : ClassicalAlgorithm, ∃ ε : ℕ → ℝ,
      Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ)) ε ∧
      ∀ x, classicalSuccess R A x ≤ ε x.length

/-- **Search problems relative to a random oracle.** Construct the classes specified above:
NP search has a deterministic polynomial-time oracle verifier and polynomially bounded
witnesses; a quantumly easy problem has one polynomial-time quantum algorithm with
superposition queries and success at least `2/3` on every input; a classically hard problem
has negligible success for every uniform probabilistic algorithm making polynomially many
classical queries. Both probabilities include the independently sampled fair-bit oracle.

The gate and initialization conventions extend `Cslib.Complexity.Classes.BQP` to witness
generation. The length register permits coherent queries of different string lengths.
Classical success is the event of eventual successful termination, without a time bound.
This is a definition of classes, with no assertion that a separating relation exists.

Source: Takashi Yamakawa and Mark Zhandry, *Verifiable quantum advantage without structure*,
FOCS 2022; Journal of the ACM 71(3), 2024; arXiv:2204.02063. -/
def_wanted randomOracleSearchClasses : RandomOracleSearchClasses

end Cslib.RandomOracleSearchWanted
