/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.QMA.QuantumOracle

/-!
# Aaronson–Kuperberg: a quantum oracle separates QMA from QCMA

The three wanted statements are the three parts of the separation of QMA from QCMA by a quantum
oracle, in the oracle-circuit model of `Cslib.Complexity.Classes.QMA.QMAPromiseWithOracle`:

* `exists_markedStateOracle_qma_not_qcma`: for some set `S` of lengths and some unit vectors
  `ψ_n`, the oracle whose unitary on `n` qubits is the reflection about `ψ_n` when `n ∈ S` and the
  identity otherwise puts the unary language of `S` in `QMA^U` and not in `QCMA^U`.
* `classicalWitness_markedState_query_lower_bound`: telling the reflection about some unit vector
  from the identity with an `m`-bit classical witness and bounded error takes
  `Ω(√(2ⁿ / (m + 1)))` queries, for every query algorithm with controlled queries
  (`Cslib.QueryModel.QueryAlgorithm`, `controlledQueryOracle`).
* `quantumWitness_markedState_one_query`: with the marked vector itself as a quantum witness, a
  uniform family of oracle circuits making one query (in the source's verifier, a controlled
  query) accepts with probability `1` under the reflection and with probability `0` under the
  identity.

## References

* [S. Aaronson and G. Kuperberg, *Quantum versus classical proofs and advice*][aaronson2007quantum]
-/

@[expose] public section

namespace Cslib.Complexity.QMA.QuantumOracleSeparationWanted

open Cslib.Complexity.Classes
open Cslib.Complexity.Classes.QMA
open Cslib.QueryModel
open MetaMathlibExt.ComplexityTheory

/-- **A quantum oracle separates QMA from QCMA.** There are a set $S$ of natural numbers and, for
each $n$, a unit vector $\psi_n \in \mathbb{C}^{2^n}$ such that, for the quantum oracle $U$ whose
unitary on inputs of length $n$ acts on $n$ qubits as the reflection $I - 2\,\psi_n \psi_n^*$
about $\psi_n$ when $n \in S$ and as the identity when $n \notin S$, the unary language
$L = \{0^n : n \in S\}$, read as the promise problem whose no-instances are the bitstrings
outside $L$, is in $\mathrm{QMA}^U$ and not in $\mathrm{QCMA}^U$.

Source: [S. Aaronson and G. Kuperberg, *Quantum versus classical proofs and advice*
(Theorem 1.1, p. 130, and its proof, pp. 136–137)][aaronson2007quantum], which chooses $S$
uniformly at random and each $\psi_n$ uniformly at random. -/
theorem_wanted exists_markedStateOracle_qma_not_qcma :
    ∃ (S : Set ℕ) (ψ : (n : ℕ) → {v : Fin (2 ^ n) → ℂ // sqNorm v = 1}),
      QMAPromiseWithOracle (markedStateOracle S ψ) (unaryLanguage S) (unaryLanguage S)ᶜ ∧
        ¬ QCMAPromiseWithOracle (markedStateOracle S ψ) (unaryLanguage S) (unaryLanguage S)ᶜ

/-- **Classical-witness query lower bound for a marked state.** There is a constant $c > 0$ such
that the following holds for all natural numbers $n$, $m$ and $T$, every finite type $W$ of
workspace values and every family $(A_w)$, indexed by the classical witnesses
$w \in \{0,1\}^m$, of $T$-query algorithms on the register of an $n$-qubit query register, a
control bit and a workspace, whose queries are controlled queries of the oracle matrix: if for
every unit vector $\psi \in \mathbb{C}^{2^n}$ some witness $w$ makes $A_w$ output true with
probability at least $2/3$ with the reflection $I - 2\,\psi \psi^*$ as the oracle matrix, and
every witness $w$ makes $A_w$ output true with probability at most $1/3$ with the identity as the
oracle matrix, then $T \ge c \sqrt{2^n / (m + 1)}$. When $m$ is at most a polynomial in $n$, this
is exponentially many queries.

Source: [S. Aaronson and G. Kuperberg, *Quantum versus classical proofs and advice*
(Theorem 3.3 and its proof, pp. 135–136)][aaronson2007quantum], whose verifier takes the
witness as input and may also make controlled queries. -/
theorem_wanted classicalWitness_markedState_query_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n m T : ℕ) (W : Type) [Fintype W] [DecidableEq W]
        (A : (Fin m → Bool) → QueryAlgorithm ((Fin (2 ^ n) × Bool) × W) T),
        (∀ ψ : Fin (2 ^ n) → ℂ, sqNorm ψ = 1 →
          ∃ w, 2 / 3 ≤ (A w).outputProb (controlledQueryOracle (markedReflection ψ) W) true) →
        (∀ w, (A w).outputProb (controlledQueryOracle 1 W) true ≤ 1 / 3) →
        c * Real.sqrt ((2 : ℝ) ^ n / ((m : ℝ) + 1)) ≤ (T : ℝ)

/-- **One query verifies a quantum witness for a marked state.** There are polynomials $a$ and
$s$ with natural-number coefficients and a polynomial-time computable map sending each bitstring
$x$ to a list of at most $s(|x|)$ instructions of an oracle circuit, exactly one of them a query
or a controlled query, each well-formed on $N = |x| + |x| + a(|x|)$ qubits for an oracle unitary
on $|x|$ qubits, such that for every bitstring $x$: for every unit vector
$\psi \in \mathbb{C}^{2^{|x|}}$, the circuit run with the reflection $I - 2\,\psi \psi^*$ as the
oracle unitary on the tensor product of the basis state of $x$, the witness $\psi$ on $|x|$
qubits and the all-zero state on $a(|x|)$ qubits accepts with probability $1$; and for every unit
vector $\varphi \in \mathbb{C}^{2^{|x|}}$, the circuit run with the identity as the oracle unitary
on the same tensor product with the witness $\varphi$ accepts with probability $0$.

Source: [S. Aaronson and G. Kuperberg, *Quantum versus classical proofs and advice*
(proof of Theorem 1.1, p. 136)][aaronson2007quantum], whose verifier applies the oracle to the
witness controlled by a qubit prepared with a Hadamard gate, applies a Hadamard gate again and
accepts when that qubit measures $1$. The Hadamard gate has irrational entries; the source does
not prove that a circuit of 2-local gates with rational entries achieves these probabilities. -/
theorem_wanted quantumWitness_markedState_one_query :
    ∃ (a s : Polynomial ℕ) (gates : List Bool → List OracleGate),
      IsPolyTime gates ∧
      (∀ x, (gates x).length ≤ s.eval x.length) ∧
      (∀ x, queryCount (gates x) = 1) ∧
      (∀ x, ∀ g ∈ gates x,
        OracleGateWellFormed (x.length + x.length + a.eval x.length) x.length g) ∧
      (∀ x (ψ : Fin (2 ^ x.length) → ℂ), sqNorm ψ = 1 →
        acceptProb
          (applyOracleCircuit (x.length + x.length + a.eval x.length) (markedReflection ψ)
            (gates x) (initState x x.length (a.eval x.length) ψ)) = 1) ∧
      (∀ x (φ : Fin (2 ^ x.length) → ℂ), sqNorm φ = 1 →
        acceptProb
          (applyOracleCircuit (x.length + x.length + a.eval x.length)
            (1 : Matrix (Fin (2 ^ x.length)) (Fin (2 ^ x.length)) ℂ)
            (gates x) (initState x x.length (a.eval x.length) φ)) = 0)

end Cslib.Complexity.QMA.QuantumOracleSeparationWanted
