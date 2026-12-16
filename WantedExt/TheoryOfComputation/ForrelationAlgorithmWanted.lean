/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Complexity.Forrelation
public import CSLibExt.Algorithms.Quantum.QueryModel

@[expose] public section

set_option autoImplicit false

namespace WantedExt.TheoryOfComputation.ForrelationAlgorithmWanted

open Matrix
open scoped BigOperators

/-- **Register of the forrelation algorithms.** For $n$ input bits, a basis state is
$((s, x), a, ())$: a selector bit $s$, an input $x \subseteq \{0, \dots, n-1\}$ given by its
set of one coordinates, an answer bit $a$, and the unit value.
See Aaronson and Ambainis, *Forrelation*, §3.2, proof of Proposition 6. -/
abbrev Register (n : ℕ) := ((Bool × Finset (Fin n)) × Bool) × Unit

/-- **Qubit values of a register basis state.** The qubits are indexed by the input coordinates
and the two Boolean indices false (the selector) and true (the answer qubit). At the basis state
$((s, x), a, ())$, coordinate $i$ has value true exactly when $i \in x$, the selector has value
$s$, and the answer qubit has value $a$.
See Aaronson and Ambainis, *Forrelation*, §3.2, proof of Proposition 6. -/
def registerBit (n : ℕ) (r : Register n) : Fin n ⊕ Bool → Bool
  | .inl i => decide (i ∈ r.1.1.2)
  | .inr false => r.1.1.1
  | .inr true => r.1.2

/-- **Elementary gate.** A unitary $U$ on the register is elementary when there are a set $S$
of at most two qubits and a unitary $V$ on the assignments $S \to \{\mathrm{false}, \mathrm{true}\}$
such that, for all basis states $r$ and $s$, the entry $U_{rs}$ is $V_{r|_S,\, s|_S}$ when $r$ and
$s$ agree on every qubit outside $S$, and $0$ otherwise.
See Aaronson and Ambainis, *Forrelation*, §3.2, proof of Proposition 6. -/
def ElementaryGate (n : ℕ) (U : Matrix.unitaryGroup (Register n) ℂ) : Prop :=
  ∃ S : Finset (Fin n ⊕ Bool), S.card ≤ 2 ∧
    ∃ V : Matrix.unitaryGroup (S → Bool) ℂ,
      ∀ r s : Register n,
        (U : Matrix (Register n) (Register n) ℂ) r s =
          if ∀ i, i ∉ S → registerBit n r i = registerBit n s i then
            (V : Matrix (S → Bool) (S → Bool) ℂ)
              (fun i => registerBit n r i) (fun i => registerBit n s i)
          else 0

/-- **Gate bound.** A $T$-query algorithm on the register uses at most $C(n+1)$ additional
gates when there are lists $L_0, \dots, L_T$ of elementary gates whose lengths sum to at most
$C(n+1)$, such that for each $t \le T$ the unitary applied after $t$ queries is the product of
$L_t$.
See Aaronson and Ambainis, *Forrelation*, §3.2, proof of Proposition 6. -/
def GateBound (n T C : ℕ)
    (A : Cslib.QueryModel.QueryAlgorithm (Register n) T) : Prop :=
  ∃ L : Fin (T + 1) → List (Matrix.unitaryGroup (Register n) ℂ),
    (∀ t U, U ∈ L t → ElementaryGate n U) ∧
    (∑ t, (L t).length) ≤ C * (n + 1) ∧
    ∀ t, A.U t.val = (L t).prod

/-- **Combined oracle input.** For Boolean functions $f$ and $g$ on the subsets of
$\{0, \dots, n-1\}$, the function on pairs $(s, x)$ of a selector bit and an input that returns
$\lnot g(x)$ when $s$ is true and $\lnot f(x)$ when $s$ is false.
See Aaronson and Ambainis, *Forrelation*, §3.2, proof of Proposition 6. -/
def combinedInput (n : ℕ) (f g : Finset (Fin n) → Bool) :
    Bool × Finset (Fin n) → Bool :=
  fun p => if p.1 then !(g p.2) else !(f p.2)

/-- **Final state of the two-query algorithm.** For a two-query algorithm $B$ on the register,
with unitaries $U_0, U_1, U_2$ and initial basis state $r_0$, and Boolean functions $f$ and $g$, the
vector $U_2\, O_{\lnot g}\, U_1\, O_{\lnot f}\, U_0\, e_{r_0}$, where $O_{\lnot f}$ and
$O_{\lnot g}$ are the bit oracles of $(s, x) \mapsto \lnot f(x)$ and $(s, x) \mapsto \lnot g(x)$.
See Aaronson and Ambainis, *Forrelation*, §3.2, proof of Proposition 6. -/
noncomputable def separateState (n : ℕ)
    (A : Cslib.QueryModel.QueryAlgorithm (Register n) 2)
    (f g : Finset (Fin n) → Bool) : Register n → ℂ :=
  (A.U 2 : Matrix (Register n) (Register n) ℂ) *ᵥ
    (Cslib.QueryModel.bitOracle (fun p : Bool × Finset (Fin n) => !(g p.2)) *ᵥ
      ((A.U 1 : Matrix (Register n) (Register n) ℂ) *ᵥ
        (Cslib.QueryModel.bitOracle (fun p : Bool × Finset (Fin n) => !(f p.2)) *ᵥ
          ((A.U 0 : Matrix (Register n) (Register n) ℂ) *ᵥ Pi.single A.init 1))))

/-- **A one-query quantum algorithm estimating forrelation.** For every number of input
bits, including zero, there are oracle-independent quantum algorithms on an input register,
a selector qubit and an answer qubit, starting with all qubits zero and accepting when the
measured selector is zero. One uses a single combined bit-oracle query; the other uses one
bit-oracle query to each function. Boolean outputs encode signs with true for +1 and false
for −1, and a bit query XORs the complement of the Boolean output into its answer qubit.
The combined oracle selects the first function at selector zero and the second at selector
one. Both algorithms accept with probability exactly (1 + forrelation f g) / 2 for every
oracle pair. There is a constant C, independent of the dimension and oracles, such that each
algorithm uses at most C (n + 1) additional gates. Each gate is an exact complex unitary on
at most two qubits, tensored with the identity on the others, with unrestricted connectivity.
Source: Scott Aaronson and Andris Ambainis, "Forrelation: A Problem That Optimally Separates
Quantum from Classical Computing", SIAM Journal on Computing 47(3) (2018), 982–1038;
STOC (2015), arXiv:1411.5729. -/
theorem_wanted exists_forrelation_algorithm :
    ∃ C : ℕ, ∀ n : ℕ,
      ∃ A : Cslib.QueryModel.QueryAlgorithm (Register n) 1,
      ∃ B : Cslib.QueryModel.QueryAlgorithm (Register n) 2,
        A.init = (((false, ∅), false), ()) ∧
        B.init = (((false, ∅), false), ()) ∧
        A.out = (fun r => !r.1.1.1) ∧
        B.out = (fun r => !r.1.1.1) ∧
        GateBound n 1 C A ∧ GateBound n 2 C B ∧
        ∀ f g : Finset (Fin n) → Bool,
          A.outputProb (Cslib.QueryModel.bitOracle (combinedInput n f g)) true =
              (1 + MathlibExt.Complexity.forrelation f g) / 2 ∧
          (∑ r ∈ Finset.univ.filter (fun r => B.out r = true),
              ‖separateState n B f g r‖ ^ 2) =
              (1 + MathlibExt.Complexity.forrelation f g) / 2

end WantedExt.TheoryOfComputation.ForrelationAlgorithmWanted
