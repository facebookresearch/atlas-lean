/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.DA.EncodedDFA
public import CSLibExt.Computability.Decidability.ReversePCP

/-!
# The reverse Post correspondence problem with a regular filter is undecidable

A wanted statement: over some finite alphabet, it is undecidable whether a finite list of dominoes
has an opposite direction PCP solution, or a reverse PCP solution, whose top word lies in a regular
language given by an encoded DFA. The two problems, and their equivalence, are in
`CSLibExt.Computability.Decidability.ReversePCP`.

## References

* B. Nagy, "Reverse Post correspondence problem and undecidability of $5' \to 3'$ string assembly
  systems", *Electronic Proceedings in Theoretical Computer Science* 451, pp. 245–260, 2026,
  doi:10.4204/EPTCS.451.17; read in arXiv:2608.24257v1: Theorem 5 (opposite direction PCP with
  regular filter, Section 3.1) and Corollary 1 (reverse PCP).
-/

set_option autoImplicit false

namespace Cslib.Decidability

open Post Cslib.Automata

/-- **The reverse Post correspondence problem with a regular filter is undecidable.** For a
sequence $s = (t_1, b_1), \ldots, (t_k, b_k)$ of dominoes, write $u(s) = t_1 \cdots t_k$ for its
top word, $\ell(s) = b_1 \cdots b_k$ for its bottom word, $\ell'(s) = b_k \cdots b_1$ for its
bottom words placed from right to left, and $x^R$ for the word $x$ read backwards. An encoded DFA
$A$ over an alphabet $\alpha$ is a deterministic finite automaton given as data: natural-number
states, a start state, a list of accepting states and a list of transitions, where the first
listed transition applies and a letter with no listed transition leaves the state unchanged;
$L(A)$ is the set of words it accepts.

There is a finite alphabet $\alpha$, with a primitive recursive coding of its letters by natural
numbers and decidable equality, such that neither of the following two properties of a pair
$(P, A)$ of a finite list $P$ of dominoes over $\alpha$ and an encoded DFA $A$ over $\alpha$ is
decidable by a multi-stack machine:

* some nonempty sequence $s$ of dominoes of $P$, repetitions allowed, has $u(s) = \ell'(s)$ and
  $u(s) \in L(A)$: the opposite direction PCP for $P$ has a solution in the filter $L(A)$;
* some nonempty sequence $s$ of dominoes of $P$, repetitions allowed, has $u(s) = \ell(s)^R$ and
  $u(s) \in L(A)$: the reverse PCP for $P$ has a solution in the filter $L(A)$.

Source: B. Nagy, "Reverse Post correspondence problem and undecidability of $5' \to 3'$ string
assembly systems", *Electronic Proceedings in Theoretical Computer Science* 451, pp. 245–260,
2026, doi:10.4204/EPTCS.451.17; read in arXiv:2608.24257v1: Theorem 5 (opposite direction PCP
with regular filter, Section 3.1) and Corollary 1 (reverse PCP). The source does not prove that
one fixed alphabet suffices: its construction builds the alphabet from the Turing machine it
simulates. -/
public theorem_wanted exists_not_tm2Decidable_filtered_oppositePCP_and_reversePCP :
    ∃ (α : Type) (_ : Fintype α) (_ : Primcodable α) (_ : DecidableEq α),
      (¬TM2Decidable fun I : List (Domino α) × EncodedDFA α ↦
        ∃ s, IsOppositeSolution I.1 s ∧ top s ∈ I.2.language) ∧
      ¬TM2Decidable fun I : List (Domino α) × EncodedDFA α ↦
        ∃ s, IsReverseSolution I.1 s ∧ top s ∈ I.2.language

end Cslib.Decidability
