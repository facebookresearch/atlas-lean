/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MATRIX DOMINATION for upper triangular matrices is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [MS12] MATRIX DOMINATION, comment:
remains NP-complete when `M` is upper triangular;
M. Yannakakis and F. Gavril, "Edge dominating sets in graphs", SIAM Journal on Applied
Mathematics 38 (1980), 364-372, doi:10.1137/0138030 (the reference Garey and Johnson give for
[MS12]).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MatrixDominationUpperTriangularDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MatrixDominationUpperTriangular

open MetaMathlibExt.Complexity.NPComplete.MatrixDomination

/-!
# MATRIX DOMINATION for upper triangular matrices is NP-complete

Given an `n × n` upper triangular matrix `M` with entries from `{0, 1}` and a positive integer
`K`, is there a set of `K` or fewer non-zero entries of `M` that dominate all others, that is, a
subset `C ⊆ {1, ..., n} × {1, ..., n}` with `|C| ≤ K` such that `M i j = 1` for all
`(i, j) ∈ C` and such that, whenever `M i j = 1`, there is an `(i', j') ∈ C` with `i = i'` or
`j = j'`?

This is the restriction of MATRIX DOMINATION
(`WantedExt.Complexity.NPComplete.MatrixDominationWanted`) to upper triangular matrices: the
instance, `WellFormed`, `Entry` and `MatrixDominationFeasible` of
`CSLibExt.Complexity.NPComplete.MatrixDominationDefs` are reused unchanged, and the restriction
`UpperTriangular` (every non-zero entry `(r, c)` has `r ≤ c`) is added to the instance class. Rows
and columns are indexed from `0`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MATRIX DOMINATION belongs to NP for upper triangular matrices.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted matrixDominationUpperTriangular_mem_NP :
    matrixDominationUpperTriangularDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MATRIX DOMINATION for upper triangular matrices.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Yannakakis and Gavril (1980) (abstract), who prove EDGE
DOMINATING SET NP-complete for bipartite graphs of maximum degree 3; listing the rows before the
columns makes the biadjacency matrix upper triangular (derived). -/
public theorem_wanted satDec_polyManyOneRed_matrixDominationUpperTriangular :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec matrixDominationUpperTriangularDec

end MetaMathlibExt.Complexity.NPComplete.MatrixDominationUpperTriangular
