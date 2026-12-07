/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM EXACT COVER is NP-complete

Source:
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition,
2000), MINIMUM EXACT COVER (decision version);
R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer
Computations* (R. E. Miller and J. W. Thatcher, eds.), Plenum Press (1972), 85-103,
doi:10.1007/978-1-4684-2001-2_9 (EXACT COVER is NP-complete).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumExactCoverDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumExactCover

/-!
# MINIMUM EXACT COVER is NP-complete

INSTANCE: a collection `C` of subsets of a finite set `S`, and a bound `K`. QUESTION: is there
a set cover `C' ⊆ C` for `S` (every element of `S` belongs to some member of `C'`) with
`∑_{c ∈ C'} |c| ≤ K`?

This is the decision version of the compendium's MINIMUM EXACT COVER, whose only
difference from MINIMUM SET COVER is the objective (the total size of the chosen sets). A cover
has `∑_{c ∈ C'} |c| ≥ |S|`, with equality exactly when its members are pairwise disjoint, so
the case `K = |S|` is EXACT COVER, NP-complete by Karp (1972); that is the reduction behind the
theorem.

`S = {0, …, n - 1}` and the members of `C` are listed as lists of elements, with the
well-formedness of `ExactCoverWanted` (each member without repetition, so its length is its
size, and with elements below `n`). `C'` is a set of positions in the list, so a subset listed
twice in `C` is two members.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MINIMUM EXACT COVER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted minimumExactCover_mem_NP :
    minimumExactCoverDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MINIMUM EXACT COVER.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM EXACT COVER; Karp (1972). -/
public theorem_wanted satDec_polyManyOneRed_minimumExactCover :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumExactCoverDec

end MetaMathlibExt.Complexity.NPComplete.MinimumExactCover
