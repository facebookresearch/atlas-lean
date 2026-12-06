/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.QMA.Definitions

@[expose] public section

namespace Cslib.QCMAWanted

open Cslib.Complexity.Classes
open Cslib.Complexity.Classes.QMA
open MetaMathlibExt.ComplexityTheory

/-!
# QCMA: quantum verification with classical witnesses

`QCMAPromise` is the class QCMA of promise problems, in the verifier-circuit model of `BQP` and
`QMAPromise`: lists of 2-local unitary gates with rational entries, generated in polynomial time
from the input `x`, acting on `|x| + m(|x|) + a(|x|)` qubits, accepting when qubit `0` measures
`1`. It is `QMAPromise` with the quantum witness replaced by a classical one: the witness register
starts in the computational basis state of a bitstring `w` of length `m(|x|)`. With `m = 0` the
witness is empty and the conditions are those of `BQP`.

The wanted statement is the chain `MA ⊆ QCMA ⊆ QMA` that accompanies the definition, with `MA` a
class of decision problems read as promise problems whose no-instances are the complement of the
yes-instances.

Source: S. Aaronson and G. Kuperberg, Quantum versus classical proofs and advice, Theory of
Computing 3 (2007), 129-157; Proceedings of the 22nd IEEE Conference on Computational Complexity
(CCC 2007); arXiv:quant-ph/0604056.
-/

/-- **QCMA for promise problems.** A pair $(\Pi_{\mathrm{yes}}, \Pi_{\mathrm{no}})$ of sets of
bitstrings is in QCMA when there are polynomials $m$, $a$ and $s$ with natural-number coefficients
and a polynomial-time computable map sending each bitstring $x$ to a list of encoded 2-local
quantum gates such that, for every bitstring $x$, writing $N = |x| + m(|x|) + a(|x|)$: the list
has at most $s(|x|)$ gates, each well-formed on $N$ qubits; if $x \in \Pi_{\mathrm{yes}}$, some
classical witness $w \in \{0,1\}^{m(|x|)}$ makes the acceptance probability of the circuit,
applied to the tensor product of the basis state of $x$, the basis state of $w$ and the all-zero
state on $a(|x|)$ qubits, at least $2/3$; and if $x \in \Pi_{\mathrm{no}}$, every classical witness
$w \in \{0,1\}^{m(|x|)}$ makes this acceptance probability at most $1/3$.

This is `QMAPromise` with the witness state restricted to computational basis states. No
condition is imposed on bitstrings outside $\Pi_{\mathrm{yes}} \cup \Pi_{\mathrm{no}}$.

Source: S. Aaronson and G. Kuperberg, Quantum versus classical proofs and advice, Theory of
Computing 3 (2007), 129-157; arXiv:quant-ph/0604056. -/
def QCMAPromise (Yes No : Set (List Bool)) : Prop :=
  ∃ (m a s : Polynomial ℕ) (gates : List Bool → List QGate),
    IsPolyTime gates ∧
    (∀ x, (gates x).length ≤ s.eval x.length) ∧
    (∀ x, ∀ g ∈ gates x,
      QGateWellFormed (x.length + m.eval x.length + a.eval x.length) g) ∧
    (∀ x ∈ Yes,
      ∃ w : List Bool, w.length = m.eval x.length ∧
        2 / 3 ≤ acceptProb
          (applyCircuit (x.length + w.length + a.eval x.length)
            (gates x) (initState x w.length (a.eval x.length) (basisState w)))) ∧
    (∀ x ∈ No,
      ∀ w : List Bool, w.length = m.eval x.length →
        acceptProb
          (applyCircuit (x.length + w.length + a.eval x.length)
            (gates x) (initState x w.length (a.eval x.length) (basisState w))) ≤ 1 / 3)

/-- **MA ⊆ QCMA ⊆ QMA.** Every decision problem $L$ in MA, read as the promise problem whose
yes-instances are the bitstrings $L$ accepts and whose no-instances are those it rejects, is in
QCMA; and every promise problem in QCMA is in QMA.

The first inclusion simulates Arthur's polynomial-time predicate by a quantum circuit with fair
coins; the second has the verifier measure the witness register in the computational basis
before running the QCMA verifier.

Source: S. Aaronson and G. Kuperberg, Quantum versus classical proofs and advice, Theory of
Computing 3 (2007), 129-157; arXiv:quant-ph/0604056. -/
theorem_wanted ma_subset_qcma_subset_qma_wanted :
    (∀ L ∈ MA, QCMAPromise (langOf L) (langOf L)ᶜ) ∧
    (∀ Yes No : Set (List Bool), QCMAPromise Yes No → QMAPromise Yes No)

end Cslib.QCMAWanted
