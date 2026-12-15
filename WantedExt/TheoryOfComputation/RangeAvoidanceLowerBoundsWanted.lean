/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.SearchProblems
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Function.DependsOn

/-!
# Range avoidance for weak circuit classes, circuit lower bounds and proof systems

Range avoidance asks, given a circuit with more outputs than inputs, for a string outside its
range. Ren, Santhanam and Wang show that algorithms for range avoidance restricted to very weak
circuit classes, with small stretch, would give circuit lower bounds that are far beyond current
techniques, and that range avoidance is in `FNP` exactly when some propositional proof system
breaks every non-uniform proof complexity generator.

This file states the precise versions of these results from Sections 5 and 6 of the full
version, not the informal overview of its Section 1.3.4, which ignores the technicalities of the
stretch functions:

* Corollary 5.4: if, for a constant `b ≥ 1` and every depth `d ≥ 1`, `AC⁰_d`-Avoid with input
  length `N` and output length `2 ^ ⌈(log₂ N) ^ b⌉` has an `FP^NP` algorithm, then
  `E^NP ⊄ NC¹`;
* Theorem 5.8 and Remark 5.9: if, for every `ε > 0`, `NC⁰_4`-Avoid with input length `N` and
  output length `N + ⌈N ^ ε⌉` has an `FP^NP` algorithm, then `E^NP` has neither formulas nor
  parity branching programs of size `2 ^ (o(n))`;
* Theorem 6.6, items 1 and 4: Avoid for circuits of some constant stretch `c` is in `FNP`
  exactly when, for some constant `c`, some propositional proof system breaks every non-uniform
  proof complexity generator of stretch `c`.

Circuits are the flat Boolean circuits of `Cslib.Complexity.Classes` (`ACGate`), with a list of
output gates, and instances are encoded with the canonical bitstring encoding of
`(n, gates, outputs)`, each gate written as its (kind, references) pair. Algorithms read these
encodings: a different, efficiently inequivalent encoding could make the problems easier.
Oracle algorithms use `evalOracle`, as `PWithOracle` does, with an `NP` oracle. `E^NP` is
defined by exponential padding into `P^NP`, and `NC¹` is non-uniform, as in circuit lower
bounds. Lower bounds hold on infinitely many input lengths: a language outside
`Formula[2 ^ (o(n))]` needs formulas of size more than `2 ^ (δ n)` for some `δ > 0` and
infinitely many `n`.

The output length `2 ^ ⌈(log₂ N) ^ b⌉` rounds up. For `b = 1` it is `N` exactly at the powers of
two, where no instance has positive stretch, and more than `N` elsewhere, so the hypothesis of
Corollary 5.4 is not vacuous for `b = 1`. With rounding down, `b = 1` would give no instance at
all.

## References

* [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
  (Sections 1.3.4, 5 and 6)][ren2022range]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.RangeAvoidanceLowerBoundsWanted

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Classes Cslib.SearchProblemsWanted

/-! ### Multi-output circuits and their encoding -/

/-- A multi-output flat Boolean circuit on `n` inputs: its gates, each referring to earlier
gates, and the list of gates that carry its outputs, in order.

Source: introduced here, for the circuits of
[H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Problem 1.1)][ren2022range]. -/
structure MultiCircuit (n : ℕ) where
  /-- The gates of the circuit. -/
  gates : List (ACGate n)
  /-- The gate carrying each output. -/
  outputs : List ℕ

/-- The outputs of a multi-output circuit on an input: the values of its output gates, a gate
index outside the circuit reading as false.

Source: introduced here, for the circuits of
[H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Problem 1.1)][ren2022range]. -/
def MultiCircuit.eval {n : ℕ} (C : MultiCircuit n) (x : Fin n → Bool) : List Bool :=
  C.outputs.map fun o => (circuitEval C.gates x).getD o false

/-- A string `y` avoids the range of a multi-output circuit when it has as many bits as the
circuit has outputs and differs from the outputs of the circuit on every input.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Problem 1.1)][ren2022range]. -/
def MultiCircuit.Avoids {n : ℕ} (C : MultiCircuit n) (y : List Bool) : Prop :=
  y.length = C.outputs.length ∧ ∀ x : Fin n → Bool, C.eval x ≠ y

/-- The bitstring encoding of a multi-output circuit on `n` inputs: the canonical encoding of the
triple of `n`, the (kind, references) pairs of its gates, and its output gates.

Source: introduced here, for the circuit encodings of
[H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Problem 1.1)][ren2022range]. -/
def MultiCircuit.encode {n : ℕ} (C : MultiCircuit n) : List Bool :=
  bitEncode (n, C.gates.map acGateToPair, C.outputs)

/-- Decoding a multi-output circuit: decode the triple of the number of inputs, the gate pairs
and the output gates, and decode each gate with `acGateOfPair`. Decoded circuits have no mod
gates.

Source: introduced here, for the circuit encodings of
[H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Problem 1.1)][ren2022range]. -/
def decodeCircuit (s : List Bool) : Option (Σ n : ℕ, MultiCircuit n) :=
  (bitDecode (α := ℕ × List (ℕ × List ℕ) × List ℕ) s).map fun t =>
    ⟨t.1, ⟨t.2.1.map acGateOfPair, t.2.2⟩⟩

/-- Range avoidance restricted to the circuits satisfying `Valid`. The instance is a bitstring
that decodes to a well-formed multi-output circuit with more outputs than inputs and satisfying
`Valid`; an answer is a string that avoids its range. Other bitstrings have no answers.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Problem 1.1)][ren2022range]. -/
noncomputable def avoidRel (Valid : (n : ℕ) → MultiCircuit n → Prop) : SearchRel := by
  classical
  exact fun s y =>
    match decodeCircuit s with
    | none => false
    | some ⟨n, C⟩ =>
      decide (WellFormedCircuit C.gates ∧ n < C.outputs.length ∧ Valid n C ∧ C.Avoids y)

/-! ### Circuit classes of the instances -/

/-- Instances of `AC⁰_d`-Avoid with output length `ℓ`: on `N` inputs, the circuit has `ℓ N`
outputs and depth at most `d`, and every output is computed by a circuit of depth at most `d`
with no mod gates and at most `N ^ k + k` gates, the last of which gives the output.

And and or gates have unbounded fan-in. Input and constant gates have depth `0`, and every other
gate, a negation included, has depth one more than the largest depth of the gates it reads (`1`
when it reads none).

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Theorem 5.2 and Corollary 5.4)][ren2022range]. -/
def AC0Valid (d k : ℕ) (ℓ : ℕ → ℕ) (n : ℕ) (C : MultiCircuit n) : Prop :=
  C.outputs.length = ℓ n ∧ circuitDepth C.gates ≤ d ∧
    ∀ o ∈ C.outputs, ∃ D : List (ACGate n), WellFormedCircuit D ∧ IsModFree D ∧
      D.length ≤ n ^ k + k ∧ circuitDepth D ≤ d ∧
      ∀ x : Fin n → Bool, (circuitEval D x).getLast? = some ((circuitEval C.gates x).getD o false)

/-- Instances of `NC⁰_k`-Avoid with output length `ℓ`: on `N` inputs, the circuit has `ℓ N`
outputs, and every output depends on at most `k` inputs.

The circuit itself is arbitrary. With an `NP` oracle, the inputs that an output depends on can
be found, so for `FP^NP` algorithms this agrees with giving each output by its at most `k`
inputs and a function of them.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Section 5.2 and Theorem 5.8)][ren2022range]. -/
def NC0Valid (k : ℕ) (ℓ : ℕ → ℕ) (n : ℕ) (C : MultiCircuit n) : Prop :=
  C.outputs.length = ℓ n ∧
    ∀ o ∈ C.outputs, ∃ S : Finset (Fin n), S.card ≤ k ∧
      DependsOn (fun x : Fin n → Bool => (circuitEval C.gates x).getD o false) (S : Set (Fin n))

/-! ### Oracle algorithms, `E^NP` and the lower-bound classes -/

/-- A search relation has an `FP^NP` algorithm when a polynomial-time oracle machine with an
oracle in `NP` outputs a solution on every instance that has one. The machine is the one of
`PWithOracle`: polynomially many adaptive queries of polynomial length, chosen by a
polynomial-time function, followed by a polynomial-time output function.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Section 5)][ren2022range], with the oracle machine of `PWithOracle`. -/
def SolvableInFPNP (R : SearchRel) : Prop :=
  ∃ O ∈ NP, ∃ p q : Polynomial ℕ,
    ∃ nextQ : List Bool × List (List Bool × Bool) → List Bool,
    ∃ final : List Bool × List (List Bool × Bool) → List Bool,
    IsPolyTime nextQ ∧ IsPolyTime final ∧
    ∀ x : List Bool, (∃ y, R x y = true) →
      R x (evalOracle (q.eval x.length) nextQ final O x (p.eval x.length) []) = true

/-- The exponential padding `x 0 1 ^ (2 ^ (c |x|))` of a bitstring `x`.

Source: introduced here, for the definition of `ENP`. -/
def expPad (c : ℕ) (x : List Bool) : List Bool :=
  x ++ false :: List.replicate (2 ^ (c * x.length)) true

/-- The exponential padding of a decision problem: it accepts exactly the paddings
`expPad c x` of the strings `x` that the problem accepts.

Source: introduced here, for the definition of `ENP`. -/
noncomputable def padLang (c : ℕ) (L : DecisionProblem) : DecisionProblem := by
  classical
  exact fun s => decide (∃ x, s = expPad c x ∧ L x = true)

/-- The class `E^NP` of decision problems decided in time `2 ^ (O(n))` with an `NP` oracle,
defined by padding: `L` is in `E^NP` when, for some `c`, its padding by `2 ^ (c n)` bits is in
`P^O` for an oracle `O` in `NP`.

This agrees with time `2 ^ (O(n))` oracle machines: on a padded input of length `2 ^ (c n)`,
polynomial time and polynomial-length queries are time and query length `2 ^ (O(n))` in the
length `n` of the unpadded input.

Source: introduced here, for the class `E^NP` of
[H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Section 5)][ren2022range]. -/
def ENP : DecisionComplexityClass :=
  {L | ∃ c : ℕ, ∃ O ∈ NP, padLang c L ∈ PWithOracle O}

/-- Non-uniform `NC¹`: the decision problems decided by a family of circuits of polynomial size,
fan-in at most two and depth `O(log n)`, with no uniformity condition. This is `NCK 1` without
its log-space uniformity, as in the circuit lower bounds.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Corollary 5.4)][ren2022range], with the circuits of `NCK`. -/
def NC1 : DecisionComplexityClass :=
  {L | ∃ c, ∃ p : Polynomial ℕ, ∃ C : (n : ℕ) → List (ACGate n),
    ∀ n, WellFormedCircuit (C n) ∧ IsModFree (C n) ∧ IsFanInLeTwo (C n) ∧
      (C n).length ≤ p.eval n ∧
      circuitDepth (C n) ≤ c * (Nat.log 2 (n + 1) + 1) ∧
      ∀ x : List Bool, x.length = n →
        (L x = true ↔
          (circuitEval (C n) (fun i => x.getD (i : ℕ) false)).getLast? = some true)}

/-- Boolean formulas on `n` variables: variables, constants, negation, and binary conjunction and
disjunction.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Theorem 5.8)][ren2022range]. -/
inductive Formula (n : ℕ) where
  | var : Fin n → Formula n
  | const : Bool → Formula n
  | not : Formula n → Formula n
  | and : Formula n → Formula n → Formula n
  | or : Formula n → Formula n → Formula n

/-- The value of a formula on an assignment of its variables.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Theorem 5.8)][ren2022range]. -/
def Formula.eval {n : ℕ} : Formula n → (Fin n → Bool) → Bool
  | .var i, x => x i
  | .const b, _ => b
  | .not f, x => !f.eval x
  | .and f g, x => f.eval x && g.eval x
  | .or f g, x => f.eval x || g.eval x

/-- The size of a formula: its number of leaves, variables and constants.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Theorem 5.8)][ren2022range]. -/
def Formula.size {n : ℕ} : Formula n → ℕ
  | .var _ => 1
  | .const _ => 1
  | .not f => f.size
  | .and f g => f.size + g.size
  | .or f g => f.size + g.size

/-- A parity (mod-2) branching program on `n` inputs: a directed acyclic graph with a source and
a sink whose edges are labelled by literals or by the constant `1`. Here the nodes are
`0, …, nodes - 1`, in a topological order, with source `0` and sink `nodes - 1`, and the edges
are a list of triples `(u, v, label)`. An edge is used only when `u < v`, and on an input `x`
only when its label holds: `none`, the constant `1`, always holds, and `some (i, b)` holds when
`x i = b`. Nodes before the source or after the sink lie on no source-to-sink path, so fixing
the source first and the sink last loses no generality.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Remark 5.9)][ren2022range]. -/
structure ParityBP (n : ℕ) where
  /-- The number of nodes. -/
  nodes : ℕ
  /-- The labelled edges. -/
  edges : List (ℕ × ℕ × Option (Fin n × Bool))

/-- Whether an edge label holds on an input.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Remark 5.9)][ren2022range]. -/
def ParityBP.labelHolds {n : ℕ} (x : Fin n → Bool) : Option (Fin n × Bool) → Bool
  | none => true
  | some (i, b) => x i == b

/-- For each node `v`, in order, the parity of the number of paths from the source to `v` that
use only edges `u → v` with `u < v` whose labels hold on the input.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Remark 5.9)][ren2022range]. -/
def ParityBP.pathParities {n : ℕ} (B : ParityBP n) (x : Fin n → Bool) : List Bool :=
  (List.range B.nodes).foldl
    (fun vals v =>
      vals ++ [(v == 0) ^^ (B.edges.filter fun e =>
          e.2.1 == v && decide (e.1 < v) && ParityBP.labelHolds x e.2.2).foldl
        (fun acc e => acc ^^ vals.getD e.1 false) false])
    []

/-- A parity branching program accepts an input when the number of source-to-sink paths whose
labels hold is odd.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Remark 5.9)][ren2022range]. -/
def ParityBP.accepts {n : ℕ} (B : ParityBP n) (x : Fin n → Bool) : Bool :=
  (B.pathParities x).getD (B.nodes - 1) false

/-- The size of a parity branching program: its number of nodes. Parallel edges with the same
label cancel in pairs, so at most `2 n + 1` of them between two nodes matter.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Remark 5.9)][ren2022range]. -/
def ParityBP.size {n : ℕ} (B : ParityBP n) : ℕ :=
  B.nodes

/-- A decision problem needs formulas of size more than `2 ^ (δ n)` on infinitely many input
lengths `n`: every formula of size at most `2 ^ (δ n)` differs from it on some input of length
`n`. A problem outside `Formula[2 ^ (o(n))]` satisfies this for some `δ > 0`.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Theorem 5.8)][ren2022range]. -/
def NeedsLargeFormulas (L : DecisionProblem) (δ : ℝ) : Prop :=
  ∀ N₀ : ℕ, ∃ n ≥ N₀, ∀ F : Formula n, (F.size : ℝ) ≤ 2 ^ (δ * n) →
    ∃ x : Fin n → Bool, F.eval x ≠ L (List.ofFn x)

/-- A decision problem needs parity branching programs of size more than `2 ^ (δ n)` on
infinitely many input lengths `n`.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Remark 5.9)][ren2022range]. -/
def NeedsLargeParityBPs (L : DecisionProblem) (δ : ℝ) : Prop :=
  ∀ N₀ : ℕ, ∃ n ≥ N₀, ∀ B : ParityBP n, (B.size : ℝ) ≤ 2 ^ (δ * n) →
    ∃ x : Fin n → Bool, B.accepts x ≠ L (List.ofFn x)

/-! ### Proof systems and proof complexity generators -/

/-- A DNF: a list of terms, each a list of literals `(i, b)` meaning that variable `i` has value
`b`.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Section 6.1.1)][ren2022range]. -/
abbrev DNF := List (List (ℕ × Bool))

/-- The value of a DNF on an assignment: true when some term has all its literals true.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Section 6.1.1)][ren2022range]. -/
def DNF.eval (φ : DNF) (a : ℕ → Bool) : Bool :=
  φ.any fun t => t.all fun l => a l.1 == l.2

/-- `TAUT`: the bitstrings that decode to a DNF true under every assignment.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Section 6.1.1)][ren2022range]. -/
def TAUT : Set (List Bool) :=
  {s | ∃ φ : DNF, bitDecode s = some φ ∧ ∀ a : ℕ → Bool, φ.eval a = true}

/-- A propositional proof system: a polynomial-time relation `Q` between formulas and proofs
that is sound, accepting only tautologies, and complete, accepting some proof of every
tautology.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Definition 6.1)][ren2022range]. -/
def IsProofSystem (Q : List Bool × List Bool → Bool) : Prop :=
  IsPolyTime Q ∧ (∀ φ π : List Bool, Q (φ, π) = true → φ ∈ TAUT) ∧
    ∀ φ ∈ TAUT, ∃ π : List Bool, Q (φ, π) = true

/-- The terms of the DNF that say that gate `j` of a circuit on `n` inputs disagrees with the
gates it reads. Input `i` is variable `i` and gate `a` is variable `n + a`. Mod gates do not
occur in the circuits this is applied to, and give no term.

Source: introduced here, for the encoding of
[H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Definition 6.2)][ren2022range]. -/
def gateTerms (n j : ℕ) : ACGate n → DNF
  | .var i => [[(n + j, true), (i.val, false)], [(n + j, false), (i.val, true)]]
  | .const b => [[(n + j, !b)]]
  | .notGate a => [[(n + j, true), (n + a, true)], [(n + j, false), (n + a, false)]]
  | .andGate l =>
    (l.map fun a => [(n + j, true), (n + a, false)]) ++
      [(n + j, false) :: l.map fun a => (n + a, true)]
  | .orGate l =>
    (l.map fun a => [(n + j, false), (n + a, true)]) ++
      [(n + j, true) :: l.map fun a => (n + a, false)]
  | .modGate _ _ => []

/-- The terms of the DNF that say that output `i` differs from `y i`. An output gate outside the
circuit reads as false, so it differs from `y i` exactly when `y i` is true.

Source: introduced here, for the encoding of
[H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Definition 6.2)][ren2022range]. -/
def outputTerms (n gateCount : ℕ) (outputs : List ℕ) (y : List Bool) : DNF :=
  (outputs.zip y).filterMap fun p =>
    if p.1 < gateCount then some [(n + p.1, !p.2)] else if p.2 then some [] else none

/-- The DNF saying that no input of the circuit `C` gives `y`: for every assignment to the inputs
and the gates, some gate disagrees with the gates it reads, or some output differs from `y`.
For a well-formed circuit with no mod gates and `y` of its output length, it is a tautology
exactly when `y` avoids the range of `C`.

Source: introduced here, for the statement `∀ x, C(x) ≠ y` of
[H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Definition 6.2 and the proof of Theorem 6.6)][ren2022range]. -/
def avoidDNF {n : ℕ} (C : MultiCircuit n) (y : List Bool) : DNF :=
  (C.gates.zipIdx.flatMap fun p => gateTerms n p.2 p.1) ++
    outputTerms n C.gates.length C.outputs y

/-- A non-uniform proof complexity generator of stretch `c`: for every `n`, a well-formed circuit
with no mod gates, `n - c` inputs and `n` outputs, whose encoding has length bounded by a
polynomial in `n`. Bounding the encoding, not only the number of gates, also bounds the fan-in of
the gates. The circuits are arbitrary otherwise.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Definition 6.2)][ren2022range]. -/
def IsGenerator (c : ℕ) (G : (n : ℕ) → MultiCircuit (n - c)) : Prop :=
  (∀ n, WellFormedCircuit (G n).gates ∧ IsModFree (G n).gates ∧ (G n).outputs.length = n) ∧
    ∃ p : Polynomial ℕ, ∀ n, (G n).encode.length ≤ p.eval n

/-- A proof system `Q` breaks a generator `G` when, for some polynomial `q` and every large
enough `n`, some `y` of length `n` has a proof of length at most `q n` of the DNF saying that
`y` avoids the range of `G n`.

The source defines security against `Q` as having, for every large enough `n` and every `y`, no
polynomial-length proof. This breaking is the strong form used by the proof of item 4 to item 1
of Theorem 6.6: proofs at every large `n`, not only at infinitely many.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Definition 6.2 and Theorem 6.6)][ren2022range]. -/
def Breaks (Q : List Bool × List Bool → Bool) {c : ℕ} (G : (n : ℕ) → MultiCircuit (n - c)) :
    Prop :=
  ∃ q : Polynomial ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ y : List Bool, y.length = n ∧
    ∃ π : List Bool, π.length ≤ q.eval n ∧ Q (bitEncode (avoidDNF (G n) y), π) = true

/-- Avoid for circuits of stretch `c` is in `FNP`: a nondeterministic polynomial-time algorithm,
given the encoding of a well-formed circuit with `n` inputs and `n + c` outputs, has at least
one accepting branch, and outputs on every accepting branch a string that avoids the range of
the circuit. A branch is a guess `w` of length at most a polynomial in the length of the input;
it accepts when the algorithm returns `some y`.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Section 1.3.4, footnote 7, and Theorem 6.6)][ren2022range]. -/
def AvoidInFNP (c : ℕ) : Prop :=
  ∃ A : List Bool × List Bool → Option (List Bool), IsPolyTime A ∧
    ∃ p : Polynomial ℕ, ∀ (s : List Bool) (n : ℕ) (C : MultiCircuit n),
      decodeCircuit s = some ⟨n, C⟩ → WellFormedCircuit C.gates → C.outputs.length = n + c →
      (∃ w : List Bool, w.length ≤ p.eval s.length ∧ (A (s, w)).isSome) ∧
        ∀ (w y : List Bool), w.length ≤ p.eval s.length → A (s, w) = some y → C.Avoids y

/-! ### The theorem -/

/-- **Range avoidance for weak classes implies lower bounds, and Avoid in FNP.**

1. *`AC⁰`-Avoid with quasi-polynomial stretch* (Corollary 5.4). Suppose that for some `b ≥ 1`
   and every depth `d ≥ 1` and size exponent `k`, `AC⁰_d`-Avoid with input length `N`, output
   length `2 ^ ⌈(log₂ N) ^ b⌉` and outputs of `AC⁰_d` complexity at most `N ^ k + k` has an
   `FP^NP` algorithm. Then `E^NP` is not contained in non-uniform `NC¹`.
2. *`NC⁰_4`-Avoid with small stretch* (Theorem 5.8 and Remark 5.9). Suppose that for every
   `ε > 0`, `NC⁰_4`-Avoid with input length `N` and output length `N + ⌈N ^ ε⌉` has an `FP^NP`
   algorithm. Then some problem of `E^NP` needs formulas of size more than `2 ^ (δ n)`, and some
   problem of `E^NP` needs parity branching programs of size more than `2 ^ (δ' n)`, on
   infinitely many input lengths, for some `δ, δ' > 0`.
3. *Avoid in FNP* (Theorem 6.6, items 1 and 4). For some constant `c`, Avoid for circuits of
   stretch `c` is in `FNP`, if and only if, for some constant `c`, some propositional proof
   system breaks every non-uniform proof complexity generator of stretch `c`.

The source's informal overview (Theorem 1.18) says that Avoid is in `FNP` exactly when a proof
system breaks every non-uniform generator; item 3 states its precise form, for a constant
stretch.

Source: [H. Ren, R. Santhanam and Z. Wang, *On the Range Avoidance Problem for Circuits*
(Corollary 5.4, Theorem 5.8, Remark 5.9 and Theorem 6.6)][ren2022range]. -/
public theorem_wanted rsw_weak_class_avoid_implies_lower_bounds :
    ((∃ b : ℝ, 1 ≤ b ∧ ∀ d k : ℕ, 1 ≤ d →
        SolvableInFPNP (avoidRel (AC0Valid d k fun N => 2 ^ ⌈(Real.logb 2 N) ^ b⌉₊))) →
      ¬ ENP ⊆ NC1) ∧
    ((∀ ε : ℝ, 0 < ε →
        SolvableInFPNP (avoidRel (NC0Valid 4 fun N => N + ⌈(N : ℝ) ^ ε⌉₊))) →
      (∃ L ∈ ENP, ∃ δ : ℝ, 0 < δ ∧ NeedsLargeFormulas L δ) ∧
        ∃ L ∈ ENP, ∃ δ : ℝ, 0 < δ ∧ NeedsLargeParityBPs L δ) ∧
    ((∃ c : ℕ, AvoidInFNP c) ↔
      ∃ c : ℕ, ∃ Q : List Bool × List Bool → Bool, IsProofSystem Q ∧
        ∀ G : (n : ℕ) → MultiCircuit (n - c), IsGenerator c G → Breaks Q G)

end Cslib.RangeAvoidanceLowerBoundsWanted
