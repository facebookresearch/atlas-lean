/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.CircuitSemantics
public import CSLibExt.Computability.Complexity.QuantumGates.InputFraming
public import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay

/-!
# One-way puzzles

A circuit presentation of the classical-output quantum definition of Khurana and Tomer.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Cslib.OneWayPuzzleWanted

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding

/-- A uniform quantum polynomial-time procedure with classical output, using
rational-entry, 2-local unitary circuits. Classical post-processing receives
both the input and the computational-basis measurement. -/
structure QuantumProcedure (α : Type) [MetaMathlibExt.BitstringEncoding α] where
  ancillas : Polynomial ℕ
  gateBound : Polynomial ℕ
  gates : List Bool → List QGate
  post : List Bool × List Bool → α
  gates_polyTime : IsPolyTime gates
  post_polyTime : IsPolyTime post
  gates_length : ∀ x, (gates x).length ≤ gateBound.eval x.length
  gates_wellFormed : ∀ x, ∀ g ∈ gates x,
    QGateWellFormed (x.length + ancillas.eval x.length) g

/-- Number of working qubits, including zero-initialized ancillas. -/
def QuantumProcedure.qubits {α : Type} [MetaMathlibExt.BitstringEncoding α]
    (A : QuantumProcedure α) (x : List Bool) : ℕ :=
  x.length + A.ancillas.eval x.length

/-- Born weight of a computational-basis outcome of the procedure. -/
noncomputable def QuantumProcedure.outcomeProb
    {α : Type} [MetaMathlibExt.BitstringEncoding α]
    (A : QuantumProcedure α) (x : List Bool) (y : Fin (2 ^ A.qubits x)) : ℝ :=
  Complex.normSq (applyCircuit (A.qubits x) (A.gates x)
    (bqpInitState x (A.ancillas.eval x.length)) y)

/-- Classical output obtained by decoding and post-processing an outcome. -/
def QuantumProcedure.output {α : Type} [MetaMathlibExt.BitstringEncoding α]
    (A : QuantumProcedure α) (x : List Bool) (y : Fin (2 ^ A.qubits x)) : α :=
  A.post (x, measuredBits (A.qubits x) y)

/-- Each outcome has nonnegative probability. -/
theorem QuantumProcedure.outcomeProb_nonneg
    {α : Type} [MetaMathlibExt.BitstringEncoding α]
    (A : QuantumProcedure α) (x : List Bool) (y : Fin (2 ^ A.qubits x)) :
    0 ≤ A.outcomeProb x y :=
  Complex.normSq_nonneg _

/-- The outcome weights sum to one; with `QuantumProcedure.outcomeProb_nonneg` they form a
probability distribution on the outcomes. -/
theorem QuantumProcedure.sum_outcomeProb
    {α : Type} [MetaMathlibExt.BitstringEncoding α]
    (A : QuantumProcedure α) (x : List Bool) :
    ∑ y : Fin (2 ^ A.qubits x), A.outcomeProb x y = 1 := by
  change (∑ y : Fin (2 ^ (x.length + A.ancillas.eval x.length)),
    Complex.normSq (applyCircuit (x.length + A.ancillas.eval x.length) (A.gates x)
      (bqpInitState x (A.ancillas.eval x.length)) y)) = 1
  have h := (sqNorm_applyCircuit (A.gates_wellFormed x)
    (bqpInitState x (A.ancillas.eval x.length))).trans
      (sqNorm_bqpInitState x (A.ancillas.eval x.length))
  simpa only [sqNorm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re] using h

/-- Probability that the classical output satisfies a Boolean predicate. -/
noncomputable def QuantumProcedure.eventProb
    {α : Type} [MetaMathlibExt.BitstringEncoding α]
    (A : QuantumProcedure α) (x : List Bool) (event : α → Bool) : ℝ :=
  ∑ y : Fin (2 ^ A.qubits x),
    if event (A.output x y) = true then A.outcomeProb x y else 0

/-- A non-uniform polynomial-size quantum adversary family, presented by a
uniform procedure and polynomially bounded classical advice indexed by the
security parameter. Advice can contain the quantum circuit description and
classical post-processing circuit; no computability condition is imposed on
its dependence on the parameter. Gate generation and post-processing remain
polynomial-time computations on the framed input, including the advice. -/
structure NonuniformAdversary where
  procedure : QuantumProcedure (List Bool)
  advice : ℕ → List Bool
  adviceBound : Polynomial ℕ
  advice_length : ∀ n, (advice n).length ≤ adviceBound.eval n

/-- The adversary's unambiguously framed input contains the unary security
parameter, the puzzle, and the advice for that parameter. -/
def NonuniformAdversary.input (A : NonuniformAdversary) (n : ℕ)
    (s : List Bool) : List Bool :=
  bitEncode ((List.replicate n true, s), A.advice n)

private theorem bitEncode_boolList_length (x : List Bool) :
    (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change (delimit [b] ++ bitEncode x).length = 3 * (x.length + 1)
    rw [List.length_append, length_delimit, ih]
    simp only [List.length_singleton]
    omega

/-- The framed input has length `12n + 6|s| + 3|a| + 3`, where `a` is the advice for `n`;
in particular it is at least `12n + 3`. -/
theorem NonuniformAdversary.input_length (A : NonuniformAdversary) (n : ℕ)
    (s : List Bool) :
    (A.input n s).length = 12 * n + 6 * s.length + 3 * (A.advice n).length + 3 := by
  change (delimit (delimit (bitEncode (List.replicate n true)) ++ bitEncode s) ++
    bitEncode (A.advice n)).length = _
  simp only [List.length_append, length_delimit, bitEncode_boolList_length,
    List.length_replicate]
  omega

/-- Honest rejection probability when the sampler receives the unary
security parameter and outputs a classical puzzle/key pair. -/
noncomputable def honestFailure
    (S : QuantumProcedure (List Bool × List Bool))
    (V : List Bool → List Bool → Bool) (n : ℕ) : ℝ :=
  S.eventProb (List.replicate n true) (fun sk => !(V sk.1 sk.2))

/-- Success probability with independent sampler and adversary measurements.
The parameter-indexed adversary receives the puzzle with `1^n` and its advice;
any accepted key counts as success. -/
noncomputable def adversarySuccess
    (S : QuantumProcedure (List Bool × List Bool))
    (V : List Bool → List Bool → Bool) (A : NonuniformAdversary) (n : ℕ) : ℝ :=
  let x := List.replicate n true
  ∑ y : Fin (2 ^ S.qubits x),
    S.outcomeProb x y *
      A.procedure.eventProb (A.input n (S.output x y).1) (V (S.output x y).1)

/-- **One-way puzzles against classical-advice adversaries**, specified as a predicate on
sampler/verifier pairs: a quantum polynomial-time sampler on `1^n` produces classical puzzle/key
pairs, honest verification fails with negligible probability, and every non-uniform polynomial-size
quantum adversary family indexed by `n` produces an accepted key from the puzzle with negligible
probability. Verification is an arbitrary Boolean predicate with no efficiency requirement. This
records the definition without asserting existence of one-way puzzles.

The sampler uses the repository's uniform `BQP` circuit presentation:
polynomially many zero ancillas and rational-entry 2-local unitary gates,
with polynomial-time classical gate generation and output post-processing.
Adversaries use the corresponding polynomial-advice presentation of
non-uniform circuits: arbitrary polynomially bounded classical advice may
encode each parameter's circuit, including its classical post-processing.
The uniform interpreter bounds gate-description generation and classical
post-processing as well as gate count and qubit count. This permits
non-uniform families, rather than only uniform adversaries. The adversary
input frames `(1^n, s)` and the advice, so the adversary's resources are
measured in `n`, the puzzle length and the advice length; no declaration here
bounds the length of sampled puzzles. The
rational-entry circuit model is the repository's presentation convention.

Both probabilities use normalized Born weights. Negligibility is Mathlib's
`SuperpolynomialDecay` in the natural security parameter; overwhelming
correctness means negligible honest failure. This is the classical-output
quantum relaxation of one-way functions with a quantum sampler.

Khurana and Tomer's adversaries also receive polynomial-size quantum advice
states (arXiv:2310.11526v4, Definition 3.2 and Section 3.1), and their verifier
is an algorithm halting on every input; here the advice is classical and the
verifier is any Boolean function.

Source: Dakshita Khurana and Kabir Tomer, "Commitments from Quantum
One-Wayness", STOC 2024, https://arxiv.org/abs/2310.11526. -/
def oneWayPuzzle (S : QuantumProcedure (List Bool × List Bool))
    (V : List Bool → List Bool → Bool) : Prop :=
  Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ))
      (honestFailure S V) ∧
    ∀ A : NonuniformAdversary,
      Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ))
        (adversarySuccess S V A)

end Cslib.OneWayPuzzleWanted
