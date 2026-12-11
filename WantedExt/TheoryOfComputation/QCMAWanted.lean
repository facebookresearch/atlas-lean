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
public import CSLibExt.Computability.Complexity.QMA.QCMA

@[expose] public section

namespace Cslib.QCMAWanted

open Cslib.Complexity.Classes
open Cslib.Complexity.Classes.QMA
open MetaMathlibExt.ComplexityTheory

/-!
# MA ⊆ QCMA ⊆ QMA

The wanted statement is the chain `MA ⊆ QCMA ⊆ QMA` for `QCMAPromise`, with `MA` a class of
decision problems read as promise problems whose no-instances are the complement of the
yes-instances.
-/

/-- **MA ⊆ QCMA ⊆ QMA.** Every decision problem $L$ in MA, read as the promise problem whose
yes-instances are the bitstrings $L$ accepts and whose no-instances are those it rejects, is in
QCMA; and every promise problem in QCMA is in QMA.

The first inclusion simulates Arthur's polynomial-time predicate by a quantum circuit with fair
coins; the second has the verifier measure the witness register in the computational basis
before running the QCMA verifier.

Source: P. Wocjan, D. Janzing and T. Beth, "Two QCMA-complete problems", Quantum Information
and Computation 3(6) (2003), Introduction, first paragraph (numbering as in
arXiv:quant-ph/0305090v1); proof: D. Aharonov and T. Naveh, "Quantum NP - A Survey",
arXiv:quant-ph/0210077 (2002), Claim 1, for QCMA of languages (Definition 4 there). -/
theorem_wanted ma_subset_qcma_subset_qma_wanted :
    (∀ L ∈ MA, QCMAPromise (langOf L) (langOf L)ᶜ) ∧
    (∀ Yes No : Set (List Bool), QCMAPromise Yes No → QMAPromise Yes No)

end Cslib.QCMAWanted
