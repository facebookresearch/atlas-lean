/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MATRIX DOMINATION is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [MS12] MATRIX DOMINATION;
M. Yannakakis and F. Gavril, "Edge dominating sets in graphs", SIAM Journal on
Applied Mathematics 38 (1980), 364-372, doi:10.1137/0138030.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MatrixDominationDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MatrixDomination

/-!
# MATRIX DOMINATION is NP-complete

INSTANCE: an `n × n` matrix `M` with entries from `{0, 1}`, and a positive integer `K`.
QUESTION: is there a set of `K` or fewer non-zero entries of `M` that dominate all others,
that is, a subset `C ⊆ {1, ..., n} × {1, ..., n}` with `|C| ≤ K` such that `M i j = 1` for all
`(i, j) ∈ C` and such that, whenever `M i j = 1`, there is an `(i', j') ∈ C` with `i = i'` or
`j = j'`?

Rows and columns are indexed from `0` here.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MATRIX DOMINATION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted matrixDomination_mem_NP :
    matrixDominationDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MATRIX DOMINATION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Yannakakis and Gavril (1980) (abstract), who prove EDGE
DOMINATING SET NP-complete for bipartite graphs of maximum degree 3; MATRIX DOMINATION is that
problem on the biadjacency matrix (derived). -/
public theorem_wanted satDec_polyManyOneRed_matrixDomination :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec matrixDominationDec

end MetaMathlibExt.Complexity.NPComplete.MatrixDomination
