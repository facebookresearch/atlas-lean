/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.QCMA
public import CSLibExt.Algorithms.Quantum.QueryModel

/-!
# Quantum oracles and oracle verifier circuits

A *quantum oracle* is a sequence of unitaries `U_n`, the unitary `U_n` acting on `width n` qubits
(`QuantumOracle`). An *oracle circuit* is a list of instructions (`OracleGate`), each an encoded
2-local gate with rational entries (`QGate`), a query or a controlled query. Run on a state of `N`
qubits with an `n`-qubit unitary `V` as the oracle, `query t` applies `V` to the block of qubits
`t, t + 1, …, t + n - 1`, qubit `t` least significant as in `tensorProd`, and
`controlledQuery c t` applies it to the part of the state where qubit `c` is `1`
(`applyOracleGate`, `applyOracleCircuit`). A query is one instruction, so it counts once toward
the size of a circuit; `queryCount` counts the queries of a circuit.

`QMAPromiseWithOracle U` and `QCMAPromiseWithOracle U` are `QMAPromise` and `QCMAPromise` with
oracle circuits: the circuit for an input `x` is computed in polynomial time from `x` alone, its
queries call `U_{|x|}`, and the acceptance probability is the Born probability that qubit `0`
measures `1`.

`markedReflection ψ` is the matrix `1 - 2 ψ ψ*`. For a unit vector `ψ` it negates `ψ`, fixes the
vectors orthogonal to `ψ` and is unitary. `markedStateOracle S ψ` is the quantum oracle whose
unitary on `n` qubits is the reflection about the unit vector `ψ n` when `n ∈ S` and the identity
otherwise, and `unaryLanguage S` is the language of the strings `0ⁿ` with `n ∈ S`. For the query
algorithms of `Cslib.QueryModel`, `controlledQueryOracle V W` is the controlled query of an
`n`-qubit matrix `V` on the register of an `n`-qubit query register, a control bit and a
workspace `W`.

## Main statements

* `applyOracleCircuit_map_gate`: an oracle circuit of gates only acts as the circuit of these
  gates.
* `applyOracleCircuit_one`: run with the identity oracle, an oracle circuit acts as the circuit of
  its gates, its queries deleted.
* `markedReflection_mulVec_self`, `markedReflection_mulVec_of_orthogonal`,
  `markedReflection_mem_unitaryGroup`: properties of the reflection about a unit vector.
* `controlledQueryOracle_mem_unitaryGroup`: the controlled query of a unitary matrix is unitary.

## References

* [S. Aaronson and G. Kuperberg, *Quantum versus classical proofs and advice*
  (§2, pp. 133–134)][aaronson2007quantum]
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA

set_option autoImplicit false

open MetaMathlibExt.ComplexityTheory
open scoped Matrix Kronecker

/-! ### Oracle circuits -/

/-- **Instruction of an oracle circuit.** An instruction of an oracle circuit is an encoded
2-local quantum gate; a query, given by a qubit `t`, which applies the oracle unitary to the block
of qubits starting at qubit `t`; or a controlled query, given by qubits `c` and `t`, which applies
the oracle unitary to the block of qubits starting at qubit `t` when qubit `c` is `1`. The oracle
unitary is not part of an instruction: it is supplied when the circuit is run. No instruction
applies the inverse of the oracle unitary.

Source: [S. Aaronson and G. Kuperberg, *Quantum versus classical proofs and advice*
(§2, pp. 133–134)][aaronson2007quantum], which queries a quantum oracle on an answer register,
discusses queries controlled by a qubit and queries of the inverse, and notes that its oracles are
self-inverse. -/
inductive OracleGate where
  /-- An encoded 2-local quantum gate. -/
  | gate (g : QGate)
  /-- A query of the oracle unitary on the block of qubits starting at qubit `target`. -/
  | query (target : ℕ)
  /-- A query of the oracle unitary on the block of qubits starting at qubit `target`, controlled
  by qubit `control`. -/
  | controlledQuery (control target : ℕ)

open MetaMathlibExt.BitstringEncoding in
/-- An instruction is encoded by a tag, `[false]` for a gate, `[true, false]` for a query and
`[true, true]` for a controlled query, followed by the encoding of its data. -/
instance : MetaMathlibExt.BitstringEncoding OracleGate where
  encode
    | .gate g => false :: bitEncode g
    | .query t => true :: false :: bitEncode t
    | .controlledQuery c t => true :: true :: bitEncode (c, t)
  decode
    | false :: rest => (bitDecode rest).map OracleGate.gate
    | true :: false :: rest => (bitDecode rest).map OracleGate.query
    | true :: true :: rest =>
      (bitDecode rest).map fun p : ℕ × ℕ => OracleGate.controlledQuery p.1 p.2
    | [] => none
    | [true] => none
  decode_encode g := by cases g <;> simp only [bitDecode_bitEncode, Option.map_some]

/-- **Block of digits of a natural number.** For natural numbers $t$, $n$ and $s$, the number
$\lfloor s / 2^t \rfloor \bmod 2^n$, whose binary digits are the digits of $s$ at positions
$t, t + 1, \dots, t + n - 1$, the digit at position $t$ least significant. -/
def qBlock (t n s : ℕ) : Fin (2 ^ n) :=
  ⟨s / 2 ^ t % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩

/-- **Replacing a block of digits of an index.** For natural numbers $N$, $t$, $n$, $s$ and
$u < 2^n$, the index $(s - b \cdot 2^t + u \cdot 2^t) \bmod 2^N$, where $b$ is the block of
digits of $s$ at positions $t, \dots, t + n - 1$ (`qBlock`). As $b \cdot 2^t \le s$, the
subtraction of natural numbers does not truncate, and this is $s$ with its digits at positions
$t, \dots, t + n - 1$ replaced by the digits of $u$, reduced modulo $2^N$. -/
def setQBlock (N t n s : ℕ) (u : Fin (2 ^ n)) : Fin (2 ^ N) :=
  ⟨(s - (qBlock t n s).val * 2 ^ t + u.val * 2 ^ t) % 2 ^ N, Nat.mod_lt _ (Nat.two_pow_pos N)⟩

/-- **Applying a matrix to a block of qubits.** For a number $N$ of qubits, a qubit $t$, a
$2^n \times 2^n$ complex matrix $V$ and a state $\psi$ on $N$ qubits, the state whose value at a
basis index $s$ is $\sum_{u} V_{b(s), u}\, \psi(s[u])$, the sum over $u < 2^n$, where $b(s)$ is
the block of digits of $s$ at positions $t, \dots, t + n - 1$ and $s[u]$ is $s$ with this block
replaced by $u$ (`setQBlock`). When $t + n \le N$, this is $V$ acting on qubits
$t, \dots, t + n - 1$, qubit $t$ the least significant, tensored with the identity on the other
qubits. -/
def applyBlock (N t : ℕ) {n : ℕ} (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : Fin (2 ^ N) → ℂ) : Fin (2 ^ N) → ℂ :=
  fun s => ∑ u : Fin (2 ^ n), V (qBlock t n s.val) u * ψ (setQBlock N t n s.val u)

/-- **Applying a controlled matrix to a block of qubits.** For a number $N$ of qubits, qubits $c$
and $t$, a $2^n \times 2^n$ complex matrix $V$ and a state $\psi$ on $N$ qubits, the state whose
value at a basis index $s$ is the value at $s$ of $V$ applied to the block of qubits
$t, \dots, t + n - 1$ of $\psi$ (`applyBlock`) when qubit $c$ of $s$ is $1$, and $\psi(s)$ when it
is $0$. When $t + n \le N$, $c < N$ and $c$ is not among $t, \dots, t + n - 1$, this is
$|0\rangle\langle 0| \otimes I + |1\rangle\langle 1| \otimes V$, with $|0\rangle\langle 0|$ and
$|1\rangle\langle 1|$ acting on qubit $c$ and $V$ on qubits $t, \dots, t + n - 1$. -/
def applyControlledBlock (N c t : ℕ) {n : ℕ} (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : Fin (2 ^ N) → ℂ) : Fin (2 ^ N) → ℂ :=
  fun s => if qBit c s.val = 1 then applyBlock N t V ψ s else ψ s

/-- **Applying an instruction of an oracle circuit.** For a number $N$ of qubits and a
$2^n \times 2^n$ complex matrix $V$, the oracle unitary, an instruction acts on a state on $N$
qubits as follows: a gate as in `applyGate`; a query of qubit $t$ by applying $V$ to the block of
qubits $t, \dots, t + n - 1$ (`applyBlock`); a controlled query of qubits $c$ and $t$ by applying
$V$ to that block when qubit $c$ is $1$ (`applyControlledBlock`).

Source: [S. Aaronson and G. Kuperberg, *Quantum versus classical proofs and advice*
(§2, pp. 133–134)][aaronson2007quantum]. -/
def applyOracleGate (N : ℕ) {n : ℕ} (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    OracleGate → (Fin (2 ^ N) → ℂ) → Fin (2 ^ N) → ℂ
  | .gate g => applyGate N g
  | .query t => applyBlock N t V
  | .controlledQuery c t => applyControlledBlock N c t V

/-- **Applying an oracle circuit.** For a number $N$ of qubits, a $2^n \times 2^n$ complex matrix
$V$, the oracle unitary, a list of instructions $g_1, \dots, g_k$ and a state $\psi$ on $N$ qubits,
the state obtained by applying $g_1$ to $\psi$ (`applyOracleGate`), then $g_2$ to the result, and
so on up to $g_k$. For the empty list it is $\psi$ itself. -/
def applyOracleCircuit (N : ℕ) {n : ℕ} (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (gs : List OracleGate) (ψ : Fin (2 ^ N) → ℂ) : Fin (2 ^ N) → ℂ :=
  gs.foldl (fun φ g => applyOracleGate N V g φ) ψ

/-- **Well-formed instruction.** On $N$ qubits, with an oracle unitary on $n$ qubits, a gate is
well-formed when it is well-formed on $N$ qubits (`QGateWellFormed`); a query of qubit $t$ when
$t + n \le N$; and a controlled query of qubits $c$ and $t$ when $t + n \le N$, $c < N$ and $c$ is
not among the qubits $t, \dots, t + n - 1$. -/
def OracleGateWellFormed (N n : ℕ) : OracleGate → Prop
  | .gate g => QGateWellFormed N g
  | .query t => t + n ≤ N
  | .controlledQuery c t => t + n ≤ N ∧ c < N ∧ (c < t ∨ t + n ≤ c)

/-- **Query instructions.** An instruction is a query when it is a query or a controlled query,
and not a gate. -/
def OracleGate.isQuery : OracleGate → Bool
  | .gate _ => false
  | .query _ => true
  | .controlledQuery _ _ => true

/-- **Gate of an instruction.** The encoded gate of an instruction that is a gate, and nothing for
a query or a controlled query. -/
def OracleGate.gate? : OracleGate → Option QGate
  | .gate g => some g
  | .query _ => none
  | .controlledQuery _ _ => none

/-- **Number of queries of an oracle circuit.** The number of instructions of a list that are
queries or controlled queries. -/
def queryCount (gs : List OracleGate) : ℕ :=
  gs.countP OracleGate.isQuery

/-! ### Quantum oracles and the oracle classes -/

/-- **Quantum oracle.** A quantum oracle is a sequence of unitary matrices $U_n$, the matrix $U_n$
acting on a number $w(n)$ of qubits, its width. In `QMAPromiseWithOracle` and
`QCMAPromiseWithOracle`, the circuit for an input of length $n$ queries $U_n$ only.

Source: [S. Aaronson and G. Kuperberg, *Quantum versus classical proofs and advice*
(§2, p. 133)][aaronson2007quantum], which takes the width to be a polynomial. -/
structure QuantumOracle where
  /-- The number of qubits of the unitary queried on inputs of length `n`. -/
  width : ℕ → ℕ
  /-- The matrix queried on inputs of length `n`. -/
  unitary : (n : ℕ) → Matrix (Fin (2 ^ width n)) (Fin (2 ^ width n)) ℂ
  /-- The matrix queried on inputs of length `n` is unitary. -/
  unitary_mem_unitaryGroup : ∀ n, unitary n ∈ Matrix.unitaryGroup (Fin (2 ^ width n)) ℂ

/-- **QMA relative to a quantum oracle.** For a quantum oracle $U$, a pair
$(\Pi_{\mathrm{yes}}, \Pi_{\mathrm{no}})$ of sets of bitstrings is in $\mathrm{QMA}^U$ when there
are polynomials $m$, $a$ and $s$ with natural-number coefficients and a polynomial-time computable
map sending each bitstring $x$ to a list of instructions of an oracle circuit such that, for every
bitstring $x$, writing $N = |x| + m(|x|) + a(|x|)$: the list has at most $s(|x|)$ instructions,
each well-formed on $N$ qubits for the width of $U_{|x|}$; if $x \in \Pi_{\mathrm{yes}}$, some
state $\psi$ on $m(|x|)$ qubits with squared norm $1$ makes the acceptance probability of the
oracle circuit, run with the oracle unitary $U_{|x|}$ on the tensor product of the basis state of
$x$, $\psi$ and the all-zero state on $a(|x|)$ qubits, at least $2/3$; and if
$x \in \Pi_{\mathrm{no}}$, every state $\psi$ on $m(|x|)$ qubits with squared norm $1$ makes this
acceptance probability at most $1/3$.

The map computing the circuits reads only the input $x$ and makes no oracle call; the circuit
reaches $U_{|x|}$ only through its query and controlled-query instructions, each of which is one
instruction. No condition is imposed on bitstrings outside
$\Pi_{\mathrm{yes}} \cup \Pi_{\mathrm{no}}$.

Source: [S. Aaronson and G. Kuperberg, *Quantum versus classical proofs and advice*
(Definition 2.1, p. 133, and §2, pp. 133–134)][aaronson2007quantum], which defines the class for
languages. -/
def QMAPromiseWithOracle (U : QuantumOracle) (Yes No : Set (List Bool)) : Prop :=
  ∃ (m a s : Polynomial ℕ) (gates : List Bool → List OracleGate),
    IsPolyTime gates ∧
    (∀ x, (gates x).length ≤ s.eval x.length) ∧
    (∀ x, ∀ g ∈ gates x,
      OracleGateWellFormed (x.length + m.eval x.length + a.eval x.length) (U.width x.length) g) ∧
    (∀ x ∈ Yes,
      ∃ ψ : Fin (2 ^ (m.eval x.length)) → ℂ, sqNorm ψ = 1 ∧
        2 / 3 ≤ acceptProb
          (applyOracleCircuit (x.length + m.eval x.length + a.eval x.length)
            (U.unitary x.length) (gates x)
            (initState x (m.eval x.length) (a.eval x.length) ψ))) ∧
    (∀ x ∈ No,
      ∀ ψ : Fin (2 ^ (m.eval x.length)) → ℂ, sqNorm ψ = 1 →
        acceptProb
          (applyOracleCircuit (x.length + m.eval x.length + a.eval x.length)
            (U.unitary x.length) (gates x)
            (initState x (m.eval x.length) (a.eval x.length) ψ)) ≤ 1 / 3)

/-- **QCMA relative to a quantum oracle.** For a quantum oracle $U$, a pair
$(\Pi_{\mathrm{yes}}, \Pi_{\mathrm{no}})$ of sets of bitstrings is in $\mathrm{QCMA}^U$ when there
are polynomials $m$, $a$ and $s$ with natural-number coefficients and a polynomial-time computable
map sending each bitstring $x$ to a list of instructions of an oracle circuit such that, for every
bitstring $x$, writing $N = |x| + m(|x|) + a(|x|)$: the list has at most $s(|x|)$ instructions,
each well-formed on $N$ qubits for the width of $U_{|x|}$; if $x \in \Pi_{\mathrm{yes}}$, some
classical witness $w \in \{0,1\}^{m(|x|)}$ makes the acceptance probability of the oracle circuit,
run with the oracle unitary $U_{|x|}$ on the tensor product of the basis state of $x$, the basis
state of $w$ and the all-zero state on $a(|x|)$ qubits, at least $2/3$; and if
$x \in \Pi_{\mathrm{no}}$, every classical witness $w \in \{0,1\}^{m(|x|)}$ makes this acceptance
probability at most $1/3$.

This is `QMAPromiseWithOracle` with the witness state restricted to computational basis states.
No condition is imposed on bitstrings outside $\Pi_{\mathrm{yes}} \cup \Pi_{\mathrm{no}}$.

Source: [S. Aaronson and G. Kuperberg, *Quantum versus classical proofs and advice*
(Definition 2.1, p. 133, and §2, pp. 133–134)][aaronson2007quantum], which defines the class for
languages. -/
def QCMAPromiseWithOracle (U : QuantumOracle) (Yes No : Set (List Bool)) : Prop :=
  ∃ (m a s : Polynomial ℕ) (gates : List Bool → List OracleGate),
    IsPolyTime gates ∧
    (∀ x, (gates x).length ≤ s.eval x.length) ∧
    (∀ x, ∀ g ∈ gates x,
      OracleGateWellFormed (x.length + m.eval x.length + a.eval x.length) (U.width x.length) g) ∧
    (∀ x ∈ Yes,
      ∃ w : List Bool, w.length = m.eval x.length ∧
        2 / 3 ≤ acceptProb
          (applyOracleCircuit (x.length + w.length + a.eval x.length)
            (U.unitary x.length) (gates x)
            (initState x w.length (a.eval x.length) (basisState w)))) ∧
    (∀ x ∈ No,
      ∀ w : List Bool, w.length = m.eval x.length →
        acceptProb
          (applyOracleCircuit (x.length + w.length + a.eval x.length)
            (U.unitary x.length) (gates x)
            (initState x w.length (a.eval x.length) (basisState w))) ≤ 1 / 3)

/-! ### Reflections about marked states -/

/-- **Reflection about a vector.** For a vector $\psi \in \mathbb{C}^{2^n}$, the
$2^n \times 2^n$ complex matrix $I - 2\,\psi \psi^*$, whose entry at $(i, j)$ is
$\delta_{ij} - 2\, \psi_i \overline{\psi_j}$. For a unit vector $\psi$ it maps $\psi$ to $-\psi$
and fixes every vector orthogonal to $\psi$.

Source: [S. Aaronson and G. Kuperberg, *Quantum versus classical proofs and advice*
(Theorem 3.3 and its proof, p. 135)][aaronson2007quantum], the oracle $U_\psi$ of a marked
state $\psi$. -/
noncomputable def markedReflection {n : ℕ} (ψ : Fin (2 ^ n) → ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  1 - (2 : ℂ) • Matrix.vecMulVec ψ (star ψ)

private theorem star_dotProduct_self_eq_sqNorm' {n : ℕ} (ψ : Fin (2 ^ n) → ℂ) :
    star ψ ⬝ᵥ ψ = (sqNorm ψ : ℂ) := by
  simp only [dotProduct, Pi.star_apply, sqNorm, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

/- The reflection about `ψ` maps `φ` to `φ - 2 ⟨ψ, φ⟩ ψ`. -/
theorem markedReflection_mulVec {n : ℕ} (ψ φ : Fin (2 ^ n) → ℂ) :
    markedReflection ψ *ᵥ φ = φ - (2 * (star ψ ⬝ᵥ φ)) • ψ := by
  rw [markedReflection, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
  ring

/- The reflection about a unit vector negates it. -/
theorem markedReflection_mulVec_self {n : ℕ} {ψ : Fin (2 ^ n) → ℂ} (hψ : sqNorm ψ = 1) :
    markedReflection ψ *ᵥ ψ = -ψ := by
  rw [markedReflection_mulVec, star_dotProduct_self_eq_sqNorm', hψ]
  ext i
  simp only [Complex.ofReal_one, mul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.neg_apply]
  ring

/- The reflection about `ψ` fixes the vectors orthogonal to `ψ`. -/
theorem markedReflection_mulVec_of_orthogonal {n : ℕ} {ψ φ : Fin (2 ^ n) → ℂ}
    (h : star ψ ⬝ᵥ φ = 0) : markedReflection ψ *ᵥ φ = φ := by
  rw [markedReflection_mulVec, h, mul_zero, zero_smul, sub_zero]

/- The reflection about a unit vector is unitary. -/
theorem markedReflection_mem_unitaryGroup {n : ℕ} {ψ : Fin (2 ^ n) → ℂ} (hψ : sqNorm ψ = 1) :
    markedReflection ψ ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  have hdot : star ψ ⬝ᵥ ψ = 1 := by
    rw [star_dotProduct_self_eq_sqNorm', hψ, Complex.ofReal_one]
  have hP : Matrix.vecMulVec ψ (star ψ) * Matrix.vecMulVec ψ (star ψ) =
      Matrix.vecMulVec ψ (star ψ) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hdot, one_smul]
  have hstar : star (markedReflection ψ) = markedReflection ψ := by
    rw [markedReflection, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_vecMulVec,
      star_star]
    congr 2
    simp
  rw [Matrix.mem_unitaryGroup_iff', hstar]
  simp only [markedReflection, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hP]
  module

open Classical in
/-- **The oracle of marked states.** For a set $S$ of natural numbers and, for each $n$, a unit
vector $\psi_n \in \mathbb{C}^{2^n}$, the quantum oracle whose unitary on inputs of length $n$
acts on $n$ qubits as the reflection $I - 2\,\psi_n \psi_n^*$ about $\psi_n$ when $n \in S$, and
as the identity when $n \notin S$.

Source: [S. Aaronson and G. Kuperberg, *Quantum versus classical proofs and advice*
(proof of Theorem 1.1, p. 136)][aaronson2007quantum], which chooses $S$ uniformly at random and
each $\psi_n$ uniformly at random. -/
noncomputable def markedStateOracle (S : Set ℕ)
    (ψ : (n : ℕ) → {v : Fin (2 ^ n) → ℂ // sqNorm v = 1}) : QuantumOracle where
  width n := n
  unitary n := if n ∈ S then markedReflection (ψ n).1 else 1
  unitary_mem_unitaryGroup n := by
    split_ifs
    · exact markedReflection_mem_unitaryGroup (ψ n).2
    · exact one_mem _

/-- **Unary language of a set of lengths.** For a set $S$ of natural numbers, the set of the
bitstrings $0^n$, made of $n$ entries false, with $n \in S$. -/
def unaryLanguage (S : Set ℕ) : Set (List Bool) :=
  {x | ∃ n ∈ S, x = List.replicate n false}

/-! ### Controlled queries in the query model -/

/-- **Controlled query of a matrix.** For a $2^n \times 2^n$ complex matrix $V$ and a type $W$ of
workspace values, the matrix on the register of an $n$-qubit query register, a control bit and a
workspace that applies $V$ to the query register when the control bit is true and leaves the
query register unchanged when it is false, leaving the control bit and the workspace unchanged.
Its entry at $((i, b), w), ((j, b'), w')$ is $V_{ij}$ if $b$ and $b'$ are both true and $w = w'$,
$\delta_{ij}$ if $b$ and $b'$ are both false and $w = w'$, and $0$ otherwise.

Source: [S. Aaronson and G. Kuperberg, *Quantum versus classical proofs and advice*
(§2, p. 134, and proof of Theorem 3.3, p. 135)][aaronson2007quantum], queries to controlled-$U$. -/
def controlledQueryOracle {n : ℕ} (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (W : Type*)
    [DecidableEq W] : Matrix ((Fin (2 ^ n) × Bool) × W) ((Fin (2 ^ n) × Bool) × W) ℂ :=
  (Matrix.blockDiagonal fun b : Bool => if b then V else 1) ⊗ₖ (1 : Matrix W W ℂ)

/-! ### Basic properties -/

/- An oracle circuit whose instructions are all gates acts as the circuit of these gates,
whatever the oracle. -/
theorem applyOracleCircuit_map_gate (N : ℕ) {n : ℕ} (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (gs : List QGate) (ψ : Fin (2 ^ N) → ℂ) :
    applyOracleCircuit N V (gs.map OracleGate.gate) ψ = applyCircuit N gs ψ := by
  simp only [applyOracleCircuit, applyCircuit, List.foldl_map]
  rfl

/- A circuit of gates only makes no query. -/
theorem queryCount_map_gate (gs : List QGate) : queryCount (gs.map OracleGate.gate) = 0 := by
  simp [queryCount, List.countP_map, OracleGate.isQuery, Function.comp_def]

/- Replacing the block of digits of an index by the block itself gives back the index. -/
theorem setQBlock_qBlock {N : ℕ} (t n : ℕ) (s : Fin (2 ^ N)) :
    setQBlock N t n s.val (qBlock t n s.val) = s := by
  apply Fin.ext
  have hle : (qBlock t n s.val).val * 2 ^ t ≤ s.val := by
    calc (qBlock t n s.val).val * 2 ^ t ≤ s.val / 2 ^ t * 2 ^ t :=
          Nat.mul_le_mul_right _ (Nat.mod_le _ _)
      _ ≤ s.val := Nat.div_mul_le_self _ _
  simp only [setQBlock]
  rw [Nat.sub_add_cancel hle, Nat.mod_eq_of_lt s.isLt]

/- A query of the identity does nothing. -/
theorem applyBlock_one (N t n : ℕ) (ψ : Fin (2 ^ N) → ℂ) :
    applyBlock N t (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ψ = ψ := by
  ext s
  simp only [applyBlock, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, setQBlock_qBlock]

/- A controlled query of the identity does nothing. -/
theorem applyControlledBlock_one (N c t n : ℕ) (ψ : Fin (2 ^ N) → ℂ) :
    applyControlledBlock N c t (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ψ = ψ := by
  ext s
  simp only [applyControlledBlock, applyBlock_one, ite_self]

/- Run with the identity matrix as the oracle unitary, an oracle circuit acts as the circuit of
its gates, its queries and controlled queries deleted. -/
theorem applyOracleCircuit_one (N n : ℕ) (gs : List OracleGate) (ψ : Fin (2 ^ N) → ℂ) :
    applyOracleCircuit N (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) gs ψ =
      applyCircuit N (gs.filterMap OracleGate.gate?) ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | gate g =>
      simp only [applyOracleCircuit, List.foldl_cons, applyOracleGate] at ih ⊢
      rw [ih]
      rfl
    | query t =>
      simp only [applyOracleCircuit, List.foldl_cons, applyOracleGate, applyBlock_one] at ih ⊢
      rw [ih]
      rfl
    | controlledQuery c t =>
      simp only [applyOracleCircuit, List.foldl_cons, applyOracleGate,
        applyControlledBlock_one] at ih ⊢
      rw [ih]
      rfl

/- For a unitary matrix `V`, the controlled query `controlledQueryOracle V W` is unitary. -/
theorem controlledQueryOracle_mem_unitaryGroup {n : ℕ}
    {V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (W : Type*) [Fintype W] [DecidableEq W] :
    controlledQueryOracle V W ∈ Matrix.unitaryGroup ((Fin (2 ^ n) × Bool) × W) ℂ := by
  have hB : Matrix.blockDiagonal (fun b : Bool => if b then V else 1) ∈
      Matrix.unitaryGroup (Fin (2 ^ n) × Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
    congr 1
    funext b
    cases b
    · simp
    · simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  exact Matrix.kronecker_mem_unitary hB (one_mem _)

end Cslib.Complexity.Classes.QMA

end
