/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.AcceptanceOperator
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# QMA and the 2-local Hamiltonian problem

QMA as a class of promise problems over the verifier circuits of `Cslib.Complexity.Classes`:
lists of 2-local unitary gates with rational entries, generated in polynomial time, acting on
`|x| + m + a` qubits for an input `x`, a witness register of `m` qubits and `a` ancilla qubits.
The initial state `initState x m a ψ` is the computational basis state of `x` on the `|x|`
low-order qubits, the witness vector `ψ` on the next `m` qubits and the all-zero state on the `a`
high-order qubits; the verifier accepts when qubit `0` measures `1`.

* `QMAPromiseWith c s` asks for a verifier family that accepts some unit witness with
  probability at least `c x` on every yes-instance `x`, and every unit witness with probability
  at most `s x` on every no-instance; the thresholds may depend on the instance.
* `QMAPromise` is the case `c = 2/3`, `s = 1/3` (`qmaPromise_iff_qmaPromiseWith`). A gap `s < c`
  makes the promise sets disjoint (`QMAPromiseWith.disjoint`, `QMAPromise.disjoint`).
* `PromiseReduces` is polynomial-time many-one reduction between promise problems.
* A 2-local Hamiltonian instance encodes a number `n` of qubits, a list of `m` 2-local terms and
  two rational thresholds `a` and `b` with `b - a ≥ 1 / (m + 1)`. A term is valid when it acts on
  qubits `i < j < n` and lists 16 entries with nonzero denominators that encode a positive
  semidefinite matrix of Frobenius norm at most `1`. `LocalHamYes` and `LocalHamNo` are the
  instances whose Hamiltonian has ground energy at most `a`, respectively at least `b`; they are
  disjoint (`disjoint_localHamYes_localHamNo`).

Since `initState x m a ψ` is by definition the image of `ψ` under `witnessEmbedding x m a`, the
acceptance probability of a verifier on it is the quadratic form of the acceptance operator
`acceptOp` (`acceptProb_applyCircuit_initState_eq_re_star_dotProduct_acceptOp_mulVec`).

This file states definitions and basic properties; it proves no membership, hardness or
error-reduction result.

Sources: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Chapter 14; J. Kempe, A. Y. Kitaev and O. Regev, The complexity of the
local Hamiltonian problem, SIAM Journal on Computing 35 (2006), 1070-1097, Section 1;
C. Marriott and J. Watrous, Quantum Arthur-Merlin games, Computational Complexity 14 (2005),
122-152 (arXiv:cs/0506068), Definition 3.1; R. de Wolf, Quantum Computing: Lecture Notes,
arXiv:1907.09415, Chapter 14.
-/

@[expose] public section

open scoped ComplexOrder
namespace Cslib.Complexity.Classes.QMA

set_option autoImplicit false

open MetaMathlibExt.ComplexityTheory

/-- **Initial state of a QMA verifier.** For a bitstring $x = (x_0, \dots, x_{n-1})$, with true
read as $1$ and false as $0$, numbers $m$ and $a$, and a vector $\psi \in \mathbb{C}^{2^m}$ (the
witness on $m$ qubits), the initial state is the tensor product of the computational basis state
of $x$, the vector $\psi$ and the all-zero state on $a$ ancilla qubits, in this order. It is the
vector on $\{0, \dots, 2^{n+m+a} - 1\}$ whose value at $s$ is $\psi(\lfloor s / 2^n \rfloor)$ if
$s < 2^{n+m}$ and $s \bmod 2^n = \sum_{k < n} x_k 2^k$, and $0$ otherwise. So $x$ occupies the
$n$ low-order bits of the index, the witness the next $m$ bits and the ancillas the $a$
high-order bits. -/
def initState (x : List Bool) (m a : ℕ) (ψ : Fin (2 ^ m) → ℂ) :
    Fin (2 ^ (x.length + m + a)) → ℂ :=
  tensorProd (tensorProd (basisState x) ψ) (zeroState a)

/-- **QMA for promise problems.** A pair $(\Pi_{\mathrm{yes}}, \Pi_{\mathrm{no}})$ of sets of
bitstrings is in QMA when there are polynomials $m$, $a$ and $s$ with natural-number coefficients
and a polynomial-time computable map sending each bitstring $x$ to a list of encoded 2-local
quantum gates such that, for every bitstring $x$, writing $N = |x| + m(|x|) + a(|x|)$: the list
has at most $s(|x|)$ gates, each well-formed on $N$ qubits; if $x \in \Pi_{\mathrm{yes}}$, some
state $\psi$ on $m(|x|)$ qubits with squared norm $1$ makes the acceptance probability of the
circuit, applied to the tensor product of the basis state of $x$, $\psi$ and the all-zero state
on $a(|x|)$ qubits, at least $2/3$; and if $x \in \Pi_{\mathrm{no}}$, every state $\psi$ on
$m(|x|)$ qubits with squared norm $1$ makes this acceptance probability at most $1/3$.

No condition is imposed on bitstrings outside $\Pi_{\mathrm{yes}} \cup \Pi_{\mathrm{no}}$. -/
def QMAPromise (Yes No : Set (List Bool)) : Prop :=
  ∃ (m a s : Polynomial ℕ) (gates : List Bool → List QGate),
    IsPolyTime gates ∧
    (∀ x, (gates x).length ≤ s.eval x.length) ∧
    (∀ x, ∀ g ∈ gates x,
      QGateWellFormed (x.length + m.eval x.length + a.eval x.length) g) ∧
    (∀ x ∈ Yes,
      ∃ ψ : Fin (2 ^ (m.eval x.length)) → ℂ, sqNorm ψ = 1 ∧
        2 / 3 ≤ acceptProb
          (applyCircuit (x.length + m.eval x.length + a.eval x.length)
            (gates x) (initState x (m.eval x.length) (a.eval x.length) ψ))) ∧
    (∀ x ∈ No,
      ∀ ψ : Fin (2 ^ (m.eval x.length)) → ℂ, sqNorm ψ = 1 →
        acceptProb
          (applyCircuit (x.length + m.eval x.length + a.eval x.length)
            (gates x) (initState x (m.eval x.length) (a.eval x.length) ψ)) ≤ 1 / 3)

/-- **Polynomial-time reduction between promise problems.** A promise problem $(Y_1, N_1)$,
given by sets $Y_1$ and $N_1$ of bitstrings, reduces to another such promise problem $(Y_2, N_2)$
when there is a polynomial-time computable map $f$ from bitstrings to bitstrings with
$f(x) \in Y_2$ for every $x \in Y_1$ and $f(x) \in N_2$ for every $x \in N_1$. -/
def PromiseReduces (Yes₁ No₁ Yes₂ No₂ : Set (List Bool)) : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ x ∈ Yes₁, f x ∈ Yes₂) ∧ (∀ x ∈ No₁, f x ∈ No₂)

/-- **Encoded 2-local Hamiltonian term.** A 2-local Hamiltonian term is encoded as a triple
$(i, j, e)$ of natural numbers $i$ and $j$, the qubits it acts on, and a list $e$ of pairs of
encoded rational numbers, the real and imaginary parts of the entries of its $4 \times 4$ matrix
in row-major order.

The encoding itself does not require $e$ to have $16$ entries or the matrix to be Hermitian; the
qubit bounds, the number of entries and positive semidefiniteness (hence Hermiticity) are part of
the validity of a term. -/
abbrev LocalTerm := ℕ × ℕ × List (RatEnc × RatEnc)

open Classical in
/-- **Embedding of a 2-local term into $n$ qubits.** Let a 2-local term act on qubits $i$ and $j$,
and let $M$ be the $4 \times 4$ complex matrix encoded by its list of entries, with rows and
columns indexed by pairs of bits. Its embedding into $n$ qubits is the $2^n \times 2^n$ complex
matrix whose entry at basis indices $s, t \in \{0, \dots, 2^n - 1\}$ is
$M_{(s_i, s_j), (t_i, t_j)}$ if $s_k = t_k$ for every $k \ne i, j$, and $0$ otherwise, where
$s_k = \lfloor s / 2^k \rfloor \bmod 2$ is bit $k$ of $s$.

When $i \ne j$ and $i, j < n$, this is $M$ acting on qubits $i$ and $j$, tensored with the
identity on the other qubits. -/
noncomputable def embedTerm (n : ℕ) (term : LocalTerm) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  fun s t =>
    if (∀ k, k ≠ term.1 → k ≠ term.2.1 → qBit k s.val = qBit k t.val) then
      (matrixOfEntries term.2.2) (qBit term.1 s.val, qBit term.2.1 s.val)
        (qBit term.1 t.val, qBit term.2.1 t.val)
    else 0

/-- **Hamiltonian of a list of 2-local terms.** For a number $n$ of qubits and a list
$h_1, \dots, h_m$ of 2-local terms, the Hamiltonian is the $2^n \times 2^n$ complex matrix
$\tilde h_1 + \dots + \tilde h_m$, where $\tilde h_l$ is the embedding of $h_l$ into $n$ qubits;
for the empty list it is the zero matrix. -/
noncomputable def hamiltonian (n : ℕ) (terms : List LocalTerm) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (terms.map (embedTerm n)).foldl (· + ·) 0

open Classical in
/-- **Ground energy of a Hermitian matrix.** For a natural number $n$, the ground energy of a
Hermitian $2^n \times 2^n$ complex matrix $H$ is the smallest eigenvalue of $H$. -/
noncomputable def groundEnergy {n : ℕ} (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hH : H.IsHermitian) : ℝ :=
  Finset.min' (Finset.univ.image hH.eigenvalues)
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- **Valid 2-local Hamiltonian term.** A 2-local term acting on qubits $i$ and $j$ with entry
list $e$ is valid on $n$ qubits when $i < j < n$, the list $e$ has exactly $16$ entries, each
entry has nonzero denominators in the encodings of both its real and its imaginary part, the
$4 \times 4$ complex matrix $M$ encoded by $e$ is positive semidefinite, and
$\sum_{p, q} |M_{pq}|^2 \le 1$, that is, $M$ has Frobenius norm at most $1$.

In particular $M$ is Hermitian and has operator norm at most $1$. -/
def localTermValid (n : ℕ) (term : LocalTerm) : Prop :=
  term.1 < term.2.1 ∧ term.2.1 < n ∧ term.2.2.length = 16 ∧
  (∀ e ∈ term.2.2, e.1.2.2 ≠ 0 ∧ e.2.2.2 ≠ 0) ∧
  (matrixOfEntries term.2.2).PosSemidef ∧
  (Finset.univ.sum (fun p : Fin 2 × Fin 2 => Finset.univ.sum
    (fun q : Fin 2 × Fin 2 => ((matrixOfEntries term.2.2) p q).re ^ 2 +
      ((matrixOfEntries term.2.2) p q).im ^ 2))) ≤ (1 : ℝ)

open Classical in
/-- **Yes-instances of the 2-local Hamiltonian problem.** A bitstring $x$ is a yes-instance when
decoding it under the canonical bitstring encoding gives a tuple $(n, (h_1, \dots, h_m), a, b)$ of
a natural number $n$, a list of 2-local terms $h_1, \dots, h_m$ and two encoded rational numbers,
whose values we also write $a$ and $b$, such that every $h_l$ is valid on $n$ qubits,
$b - a \ge 1/(m + 1)$, and the Hamiltonian $H$ of $h_1, \dots, h_m$ on $n$ qubits is Hermitian
and has ground energy at most $a$. -/
def LocalHamYes : Set (List Bool) :=
  {x | ∃ (n : ℕ) (terms : List LocalTerm) (a b : RatEnc),
    MetaMathlibExt.BitstringEncoding.bitDecode x = some (n, terms, a, b) ∧
    (∀ term ∈ terms, localTermValid n term) ∧
    (1 : ℚ) / ((terms.length : ℚ) + 1) ≤ (toRat b : ℚ) - (toRat a : ℚ) ∧
    ∃ hH : (hamiltonian n terms).IsHermitian,
      groundEnergy (hamiltonian n terms) hH ≤ ((toRat a : ℚ) : ℝ)}

/-- **No-instances of the 2-local Hamiltonian problem.** A bitstring $x$ is a no-instance when
decoding it under the canonical bitstring encoding gives a tuple $(n, (h_1, \dots, h_m), a, b)$ of
a natural number $n$, a list of 2-local terms $h_1, \dots, h_m$ and two encoded rational numbers,
whose values we also write $a$ and $b$, such that every $h_l$ is valid on $n$ qubits,
$b - a \ge 1/(m + 1)$, and the Hamiltonian $H$ of $h_1, \dots, h_m$ on $n$ qubits is Hermitian
and has ground energy at least $b$. -/
def LocalHamNo : Set (List Bool) :=
  {x | ∃ (n : ℕ) (terms : List LocalTerm) (a b : RatEnc),
    MetaMathlibExt.BitstringEncoding.bitDecode x = some (n, terms, a, b) ∧
    (∀ term ∈ terms, localTermValid n term) ∧
    (1 : ℚ) / ((terms.length : ℚ) + 1) ≤ (toRat b : ℚ) - (toRat a : ℚ) ∧
    ∃ hH : (hamiltonian n terms).IsHermitian,
      ((toRat b : ℚ) : ℝ) ≤ groundEnergy (hamiltonian n terms) hH}

/-! ### Thresholds -/

/-- **QMA promise with thresholds.** For functions $c$ and $s$ from bitstrings to real numbers, a
pair $(\Pi_{\mathrm{yes}}, \Pi_{\mathrm{no}})$ of sets of bitstrings satisfies the QMA promise with
completeness $c$ and soundness $s$ when there are polynomials $m$, $a$ and $q$ with natural-number
coefficients and a polynomial-time computable map sending each bitstring $x$ to a list of encoded
2-local quantum gates such that, for every bitstring $x$, writing $N = |x| + m(|x|) + a(|x|)$: the
list has at most $q(|x|)$ gates, each well-formed on $N$ qubits; if $x \in \Pi_{\mathrm{yes}}$,
some state $\psi$ on $m(|x|)$ qubits with squared norm $1$ makes the acceptance probability of the
circuit, applied to the tensor product of the basis state of $x$, $\psi$ and the all-zero state on
$a(|x|)$ qubits, at least $c(x)$; and if $x \in \Pi_{\mathrm{no}}$, every state $\psi$ on $m(|x|)$
qubits with squared norm $1$ makes this acceptance probability at most $s(x)$.

The thresholds may depend on the instance $x$ itself, not only on its length. No relation between
$c$ and $s$, no bound on their values and no computability condition is imposed; error-reduction
results add such conditions as hypotheses. For thresholds that depend only on $|x|$ these are the
completeness and soundness conditions of $\mathrm{QMA}(c, s)$, and $c = 2/3$, $s = 1/3$ gives
`QMAPromise`. No condition is imposed on bitstrings outside
$\Pi_{\mathrm{yes}} \cup \Pi_{\mathrm{no}}$.

Source: C. Marriott and J. Watrous, Quantum Arthur-Merlin games, Computational Complexity 14
(2005), 122-152 (arXiv:cs/0506068), Definition 3.1. -/
def QMAPromiseWith (c s : List Bool → ℝ) (Yes No : Set (List Bool)) : Prop :=
  ∃ (m a q : Polynomial ℕ) (gates : List Bool → List QGate),
    IsPolyTime gates ∧
    (∀ x, (gates x).length ≤ q.eval x.length) ∧
    (∀ x, ∀ g ∈ gates x,
      QGateWellFormed (x.length + m.eval x.length + a.eval x.length) g) ∧
    (∀ x ∈ Yes,
      ∃ ψ : Fin (2 ^ (m.eval x.length)) → ℂ, sqNorm ψ = 1 ∧
        c x ≤ acceptProb
          (applyCircuit (x.length + m.eval x.length + a.eval x.length)
            (gates x) (initState x (m.eval x.length) (a.eval x.length) ψ))) ∧
    (∀ x ∈ No,
      ∀ ψ : Fin (2 ^ (m.eval x.length)) → ℂ, sqNorm ψ = 1 →
        acceptProb
          (applyCircuit (x.length + m.eval x.length + a.eval x.length)
            (gates x) (initState x (m.eval x.length) (a.eval x.length) ψ)) ≤ s x)

/-- **QMA is the threshold promise at `2/3` and `1/3`.** `QMAPromise` is, by definition,
`QMAPromiseWith` with the constant thresholds `2/3` and `1/3`. -/
theorem qmaPromise_iff_qmaPromiseWith {Yes No : Set (List Bool)} :
    QMAPromise Yes No ↔ QMAPromiseWith (fun _ => 2 / 3) (fun _ => 1 / 3) Yes No :=
  Iff.rfl

/-- **Monotonicity of the threshold promise.** A verifier family for
`QMAPromiseWith c s Yes No` also serves smaller promise sets `Yes' ⊆ Yes` and `No' ⊆ No`, with a
completeness threshold `c'` at most `c` on `Yes'` and a soundness threshold `s'` at least `s` on
`No'`. -/
theorem QMAPromiseWith.mono {c s c' s' : List Bool → ℝ} {Yes No Yes' No' : Set (List Bool)}
    (h : QMAPromiseWith c s Yes No) (hYes : Yes' ⊆ Yes) (hNo : No' ⊆ No)
    (hc : ∀ x ∈ Yes', c' x ≤ c x) (hs : ∀ x ∈ No', s x ≤ s' x) :
    QMAPromiseWith c' s' Yes' No' := by
  obtain ⟨m, a, q, gates, hpoly, hlen, hwf, hyes, hno⟩ := h
  refine ⟨m, a, q, gates, hpoly, hlen, hwf, fun x hx => ?_,
    fun x hx ψ hψ => (hno x (hNo hx) ψ hψ).trans (hs x hx)⟩
  obtain ⟨ψ, hψ, h'⟩ := hyes x (hYes hx)
  exact ⟨ψ, hψ, (hc x hx).trans h'⟩

/-- **A gap separates the promise sets.** If `s x < c x` for every bitstring `x`, the yes- and
no-instances of `QMAPromiseWith c s` are disjoint: on a common instance some unit witness would be
accepted with probability at least `c x` while every unit witness is accepted with probability at
most `s x`. -/
theorem QMAPromiseWith.disjoint {c s : List Bool → ℝ} {Yes No : Set (List Bool)}
    (h : QMAPromiseWith c s Yes No) (hsc : ∀ x, s x < c x) : Disjoint Yes No := by
  obtain ⟨_, _, _, _, _, _, _, hyes, hno⟩ := h
  refine Set.disjoint_left.mpr fun x hY hN => ?_
  obtain ⟨ψ, hψ, hc⟩ := hyes x hY
  exact absurd (hc.trans (hno x hN ψ hψ)) (not_le.mpr (hsc x))

/-- **The promise sets of a QMA promise problem are disjoint.** -/
theorem QMAPromise.disjoint {Yes No : Set (List Bool)} (h : QMAPromise Yes No) :
    Disjoint Yes No :=
  (qmaPromise_iff_qmaPromiseWith.mp h).disjoint fun _ => by norm_num

/-! ### The initial state and the acceptance operator -/

open scoped Matrix

/-- **The initial state has the squared norm of the witness.** The basis state of `x` and the
all-zero state are unit vectors, so `initState x m a ψ` has squared norm `sqNorm ψ`; for a unit
witness it is a unit vector. -/
theorem sqNorm_initState (x : List Bool) (m a : ℕ) (ψ : Fin (2 ^ m) → ℂ) :
    sqNorm (initState x m a ψ) = sqNorm ψ := by
  unfold initState
  rw [sqNorm_tensorProd, sqNorm_tensorProd, sqNorm_basisState,
    sqNorm_zeroState, one_mul, mul_one]

/-- **Acceptance through the acceptance operator.** For well-formed gates and every witness
vector `ψ` (normalized or not), `Re ⟪ψ, Q_x ψ⟫` for the acceptance operator
`Q_x = acceptOp x m a gs` is the acceptance weight of the verifier on `initState x m a ψ`; for a
unit vector this is the acceptance probability. -/
theorem acceptProb_applyCircuit_initState_eq_re_star_dotProduct_acceptOp_mulVec
    {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (ψ : Fin (2 ^ m) → ℂ) :
    acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)) =
      (star ψ ⬝ᵥ (acceptOp x m a gs *ᵥ ψ)).re :=
  acceptProb_applyCircuit_eq_re_star_dotProduct_acceptOp_mulVec hgs ψ

/-- Bit `k` of `i` is zero when `i < 2 ^ k`. -/
private theorem qBit_eq_zero_of_lt_pow (k i : ℕ) (h : i < 2 ^ k) :
    qBit k i = 0 := by
  apply Fin.ext
  simp [qBit, Nat.div_eq_of_lt h]

/-- **Term embeddings are gate matrices.** The embedding of a 2-local term into `n` qubits equals
`gateMatrix n` of the same triple read as a gate. The agreement condition of `embedTerm` ranges
over all qubits `k ≠ i, j` and that of `gateMatrix` over the qubits `k < n` other than `i, j`;
they coincide because the bits of an index below `2 ^ n` vanish from position `n` on. -/
theorem embedTerm_eq_gateMatrix (n : ℕ) (term : LocalTerm) :
    embedTerm n term = gateMatrix n term := by
  ext s t
  simp only [embedTerm, gateMatrix]
  have hiff : (∀ k, k ≠ term.1 → k ≠ term.2.1 → qBit k s.val = qBit k t.val) ↔
      (∀ k : Fin n, k.val ≠ term.1 → k.val ≠ term.2.1 →
        qBit k.val s.val = qBit k.val t.val) := by
    constructor
    · intro h k h1 h2
      exact h k.val h1 h2
    · intro h k h1 h2
      by_cases hkn : k < n
      · exact h ⟨k, hkn⟩ h1 h2
      · have hle : 2 ^ n ≤ 2 ^ k :=
          Nat.pow_le_pow_right (by norm_num) (not_lt.mp hkn)
        have hs := qBit_eq_zero_of_lt_pow k s.val (lt_of_lt_of_le s.isLt hle)
        have ht := qBit_eq_zero_of_lt_pow k t.val (lt_of_lt_of_le t.isLt hle)
        rw [hs, ht]
  by_cases h : (∀ k, k ≠ term.1 → k ≠ term.2.1 → qBit k s.val = qBit k t.val)
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (hiff.mpr hh))]

/-- **The yes- and no-instances of the 2-local Hamiltonian problem are disjoint.** A common
instance would decode to one tuple whose Hamiltonian has ground energy at most `a` and at least
`b`, while `b - a ≥ 1 / (m + 1) > 0`. -/
theorem disjoint_localHamYes_localHamNo : Disjoint LocalHamYes LocalHamNo := by
  refine Set.disjoint_left.mpr fun x hy hn => ?_
  obtain ⟨n, terms, a, b, hdec, -, hgap, hH, hle⟩ := hy
  obtain ⟨n', terms', a', b', hdec', -, -, hH', hge⟩ := hn
  rw [hdec] at hdec'
  simp only [Option.some.injEq, Prod.mk.injEq] at hdec'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hdec'
  have hle' : ((toRat b : ℚ) : ℝ) ≤ ((toRat a : ℚ) : ℝ) := hge.trans hle
  have hpos : (0 : ℚ) < 1 / ((terms.length : ℚ) + 1) := by positivity
  have hba : (toRat a : ℚ) < (toRat b : ℚ) := by linarith
  have hbaR : ((toRat a : ℚ) : ℝ) < ((toRat b : ℚ) : ℝ) := Rat.cast_lt.mpr hba
  linarith

end Cslib.Complexity.Classes.QMA
