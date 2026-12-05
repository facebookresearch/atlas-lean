/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BANKS WINNER is NP-complete

Source:
G. J. Woeginger, "Banks winners in tournaments are difficult to recognize", Social Choice and
Welfare 20 (2003), 523-528, doi:10.1007/s003550200197 (deciding whether a given vertex is a
Banks winner is NP-complete; reduction from graph 3-colorability);
F. Brandt, F. Fischer and P. Harrenstein, "Recognizing members of the tournament equilibrium
set is NP-hard", arXiv:0711.2961 (2007), Definition 1 (the Banks set) and Section 4 (an
alternative proof of Woeginger's result, by a reduction from 3SAT).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BanksWinnerDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BanksWinner

/-!
# BANKS WINNER is NP-complete

INSTANCE: a tournament `T` on a finite vertex set `C` (an irreflexive, antisymmetric and
complete dominance relation), and a vertex `c ∈ C`.
QUESTION: is `c` a Banks winner of `T`, i.e., is `c` the top vertex (the vertex dominating all
others) of some maximal transitive subtournament of `T`? A set `X ⊆ C` is transitive when the
dominance relation is transitive on `X`, and maximal when no transitive set strictly contains it.

The vertices are `Fin n`, and the tournament is its list of arcs: `(a, b)` means that `a`
dominates `b`. Maximality is Mathlib's `Maximal` for inclusion of `Finset`s.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from 3SAT (`Cslib.Complexity.Karp.sat3Dec`).
-/

/-- **BANKS WINNER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted banksWinner_mem_NP :
    banksWinnerDec ∈ Cslib.Complexity.NP

/-- **3SAT reduces to BANKS WINNER.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Woeginger (2003); Brandt, Fischer and Harrenstein (2007).
-/
public theorem_wanted sat3Dec_polyManyOneRed_banksWinner :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec banksWinnerDec

end MetaMathlibExt.Complexity.NPComplete.BanksWinner
