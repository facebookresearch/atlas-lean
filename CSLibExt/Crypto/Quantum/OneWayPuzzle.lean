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
public import Mathlib.Computability.Partrec

/-!
# One-way puzzles

A circuit presentation of the classical-output quantum definition of Khurana and Tomer, against
adversaries with classical advice (`oneWayPuzzle`) and against adversaries that also receive
quantum advice states, as in the source (`oneWayPuzzleQuantumAdvice`). Security against
quantum-advice adversaries implies security against classical-advice ones
(`oneWayPuzzle_of_oneWayPuzzleQuantumAdvice`).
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

/-- A non-uniform polynomial-size quantum adversary family with quantum advice: a classical-advice
family (`NonuniformAdversary`) together with, for each security parameter `n`, a unit state
vector `adviceState n` on `adviceQubits(n)` qubits, for a polynomial `adviceQubits`. On the framed
input of `(1^n, s)` and the classical advice, the first `adviceQubits(n)` ancillas of the procedure
start in the advice state and the other ancillas start in `0`, so the advice register must fit
among the ancillas (`adviceQubits_le`). The advice state is an arbitrary unit vector; no
computability or efficiency condition is imposed on its dependence on `n`.

The advice states here are pure state vectors; the source's advice states `ρ_n` may be mixed.

Source: Dakshita Khurana and Kabir Tomer, "Commitments from Quantum One-Wayness", STOC 2024,
arXiv:2310.11526v4, Section 3.1 (p. 12): a quantum polynomial-sized adversary is a family of
polynomial-size quantum circuits `{C_n}` with a family of states `{ρ_n}` such that `C_n` obtains
ancilla registers set to `ρ_n`. -/
structure QuantumAdviceAdversary extends NonuniformAdversary where
  /-- The number of advice qubits, a polynomial in the security parameter. -/
  adviceQubits : Polynomial ℕ
  /-- The advice state for each security parameter. -/
  adviceState : (n : ℕ) → Fin (2 ^ adviceQubits.eval n) → ℂ
  adviceState_norm : ∀ n, sqNorm (adviceState n) = 1
  adviceQubits_le : ∀ (n : ℕ) (s : List Bool), adviceQubits.eval n ≤
    procedure.ancillas.eval (bitEncode ((List.replicate n true, s), advice n)).length

/-- Initial state of a quantum-advice adversary on the framed input `x` for `(1^n, s)`: the
basis state of `x`, followed by the advice state for `n` on the first `adviceQubits(n)` ancillas
and `0` on the remaining ancillas.

Source: Khurana and Tomer, arXiv:2310.11526v4, Section 3.1 (p. 12), where `C_n` obtains ancilla
registers set to `ρ_n`; the placement of the advice register is a presentation choice made here. -/
noncomputable def QuantumAdviceAdversary.initState (A : QuantumAdviceAdversary) (n : ℕ)
    (s : List Bool) : Fin (2 ^ A.procedure.qubits (A.input n s)) → ℂ :=
  tensorProd (basisState (A.input n s))
    (fun t => tensorProd (A.adviceState n)
      (zeroState (A.procedure.ancillas.eval (A.input n s).length - A.adviceQubits.eval n))
      (Fin.cast (by
        have h : A.adviceQubits.eval n ≤ A.procedure.ancillas.eval (A.input n s).length :=
          A.adviceQubits_le n s
        rw [Nat.add_sub_cancel' h]) t))

/-- Born weight of a computational-basis outcome of a quantum-advice adversary run on the framed
input for `(1^n, s)`.

Source: derived here, as `QuantumProcedure.outcomeProb`. -/
noncomputable def QuantumAdviceAdversary.outcomeProb (A : QuantumAdviceAdversary) (n : ℕ)
    (s : List Bool) (y : Fin (2 ^ A.procedure.qubits (A.input n s))) : ℝ :=
  Complex.normSq (applyCircuit (A.procedure.qubits (A.input n s))
    (A.procedure.gates (A.input n s)) (A.initState n s) y)

private theorem sqNorm_comp_cast {a b : ℕ} (h : 2 ^ a = 2 ^ b) (ψ : Fin (2 ^ b) → ℂ) :
    sqNorm (fun t : Fin (2 ^ a) => ψ (Fin.cast h t)) = sqNorm ψ := by
  unfold sqNorm
  exact Fintype.sum_equiv (finCongr h) _ _ (fun _ => rfl)

/-- The initial state of a quantum-advice adversary is a unit vector.

Source: derived here. -/
theorem QuantumAdviceAdversary.sqNorm_initState (A : QuantumAdviceAdversary) (n : ℕ)
    (s : List Bool) : sqNorm (A.initState n s) = 1 := by
  unfold initState
  refine (sqNorm_tensorProd _ _).trans ?_
  rw [sqNorm_basisState, one_mul, sqNorm_comp_cast, sqNorm_tensorProd, A.adviceState_norm,
    sqNorm_zeroState, one_mul]

/-- Each outcome of a quantum-advice adversary has nonnegative probability.

Source: derived here. -/
theorem QuantumAdviceAdversary.outcomeProb_nonneg (A : QuantumAdviceAdversary) (n : ℕ)
    (s : List Bool) (y : Fin (2 ^ A.procedure.qubits (A.input n s))) :
    0 ≤ A.outcomeProb n s y :=
  Complex.normSq_nonneg _

/-- The outcome weights of a quantum-advice adversary sum to one; with
`QuantumAdviceAdversary.outcomeProb_nonneg` they form a probability distribution on the outcomes.

Source: derived here. -/
theorem QuantumAdviceAdversary.sum_outcomeProb (A : QuantumAdviceAdversary) (n : ℕ)
    (s : List Bool) :
    ∑ y : Fin (2 ^ A.procedure.qubits (A.input n s)), A.outcomeProb n s y = 1 := by
  have h := (sqNorm_applyCircuit (A.procedure.gates_wellFormed (A.input n s))
    (A.initState n s)).trans (A.sqNorm_initState n s)
  simp only [sqNorm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re] at h
  exact h

/-- Probability that the classical output of a quantum-advice adversary on `(1^n, s)` satisfies a
Boolean predicate.

Source: derived here, as `QuantumProcedure.eventProb`. -/
noncomputable def QuantumAdviceAdversary.eventProb (A : QuantumAdviceAdversary) (n : ℕ)
    (s : List Bool) (event : List Bool → Bool) : ℝ :=
  ∑ y : Fin (2 ^ A.procedure.qubits (A.input n s)),
    if event (A.procedure.output (A.input n s) y) = true then A.outcomeProb n s y else 0

/-- Success probability of a quantum-advice adversary, with independent sampler and adversary
measurements: the adversary receives the puzzle with `1^n`, its classical advice and its advice
state, and any accepted key counts as success.

Source: Khurana and Tomer, arXiv:2310.11526v4, Definition 3.2 (security), the probability
`Pr[Ver(A(s), s) = ⊤]` over `(k, s) ← Samp(1^n)`. -/
noncomputable def quantumAdviceSuccess
    (S : QuantumProcedure (List Bool × List Bool))
    (V : List Bool → List Bool → Bool) (A : QuantumAdviceAdversary) (n : ℕ) : ℝ :=
  let x := List.replicate n true
  ∑ y : Fin (2 ^ S.qubits x),
    S.outcomeProb x y * A.eventProb n (S.output x y).1 (V (S.output x y).1)

/-- **One-way puzzles** (Khurana and Tomer, Definition 3.2), specified as a predicate on
sampler/verifier pairs: the verifier `V` (on puzzle and key) is computable, a quantum
polynomial-time sampler on `1^n` produces classical puzzle/key pairs, honest verification fails
with negligible probability, and every non-uniform polynomial-size quantum adversary family with
quantum advice states (`QuantumAdviceAdversary`) produces an accepted key from the puzzle with
negligible probability. The advice states are pure state vectors; the source's advice states may
be mixed. This records the definition without asserting existence of one-way puzzles.

It differs from `oneWayPuzzle` in two ways, both following the source: the adversaries also
receive quantum advice states, and the verifier is required to be computable (the source's
verifier is an unbounded algorithm that halts on every input), where `oneWayPuzzle` allows any
Boolean function. It implies `oneWayPuzzle` (`oneWayPuzzle_of_oneWayPuzzleQuantumAdvice`). The
circuit model, probabilities and negligibility are those of `oneWayPuzzle`.

Source: Dakshita Khurana and Kabir Tomer, "Commitments from Quantum One-Wayness", STOC 2024,
arXiv:2310.11526v4, Definition 3.2 (pp. 13–14) and Section 3.1 (p. 12). -/
def oneWayPuzzleQuantumAdvice (S : QuantumProcedure (List Bool × List Bool))
    (V : List Bool → List Bool → Bool) : Prop :=
  Computable₂ V ∧
    Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ))
      (honestFailure S V) ∧
    ∀ A : QuantumAdviceAdversary,
      Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ))
        (quantumAdviceSuccess S V A)

/-- A classical-advice adversary as a quantum-advice adversary with an empty advice register.

Source: derived here. -/
noncomputable def QuantumAdviceAdversary.ofNonuniform (A : NonuniformAdversary) :
    QuantumAdviceAdversary where
  toNonuniformAdversary := A
  adviceQubits := 0
  adviceState n := zeroState ((0 : Polynomial ℕ).eval n)
  adviceState_norm n := sqNorm_zeroState _
  adviceQubits_le n s := by simp

/-- With an empty advice register, the initial state is the zero-ancilla initial state of the
classical-advice adversary.

Source: derived here. -/
theorem QuantumAdviceAdversary.initState_ofNonuniform (A : NonuniformAdversary) (n : ℕ)
    (s : List Bool) :
    (ofNonuniform A).initState n s =
      bqpInitState (A.input n s) (A.procedure.ancillas.eval (A.input n s).length) := by
  funext t
  simp only [initState, ofNonuniform, bqpInitState, tensorProd, zeroState, Polynomial.eval_zero,
    pow_zero, Nat.mod_one, Nat.div_one, ite_true, one_mul]
  rfl

/-- An empty advice register does not change event probabilities.

Source: derived here. -/
theorem QuantumAdviceAdversary.eventProb_ofNonuniform (A : NonuniformAdversary) (n : ℕ)
    (s : List Bool) (event : List Bool → Bool) :
    (ofNonuniform A).eventProb n s event = A.procedure.eventProb (A.input n s) event := by
  simp only [eventProb, outcomeProb, initState_ofNonuniform, QuantumProcedure.eventProb,
    QuantumProcedure.outcomeProb]
  rfl

/-- **Quantum-advice security implies classical-advice security**: a one-way puzzle against
quantum-advice adversaries (`oneWayPuzzleQuantumAdvice`) is a one-way puzzle against
classical-advice adversaries (`oneWayPuzzle`), since a classical-advice adversary is a
quantum-advice adversary with an empty advice register and the same success probability.

Source: derived here. -/
theorem oneWayPuzzle_of_oneWayPuzzleQuantumAdvice
    {S : QuantumProcedure (List Bool × List Bool)} {V : List Bool → List Bool → Bool}
    (h : oneWayPuzzleQuantumAdvice S V) : oneWayPuzzle S V := by
  refine ⟨h.2.1, fun A => ?_⟩
  have hA := h.2.2 (QuantumAdviceAdversary.ofNonuniform A)
  have heq : quantumAdviceSuccess S V (QuantumAdviceAdversary.ofNonuniform A) =
      adversarySuccess S V A := by
    funext n
    simp only [quantumAdviceSuccess, adversarySuccess,
      QuantumAdviceAdversary.eventProb_ofNonuniform]
  rwa [heq] at hA

end Cslib.OneWayPuzzleWanted
