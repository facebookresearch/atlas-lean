/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CIRCULAR ONES SUBMATRIX is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SR14] CONSECUTIVE ONES SUBMATRIX, p. 229
(comment: the variant in which `B` must have the "circular ones" property, i.e., the columns of
`B` can be permuted so that in each row either all the `1`'s or all the `0`'s occur
consecutively, is also NP-complete; main-entry reference [Booth, 1975]);
K. S. Booth, *PQ-Tree Algorithms*, Ph.D. thesis, University of California, Berkeley (1975), as
cited by Garey and Johnson (the thesis itself was not available).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CircularOnesSubmatrixDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CircularOnesSubmatrix

open MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization
  (ConsecutiveBlockMinimizationInstance)

/-!
# CIRCULAR ONES SUBMATRIX is NP-complete

INSTANCE: an `m × n` matrix `A` of `0`'s and `1`'s and a positive integer `K`.
QUESTION: is there an `m × K` submatrix `B` of `A` that has the "circular ones" property, i.e.,
such that the columns of `B` can be permuted so that in each row either all the `1`'s or all
the `0`'s occur consecutively?

This is the variant of [SR14] CONSECUTIVE ONES SUBMATRIX
(`WantedExt.Complexity.NPComplete.ConsecutiveOnesSubmatrixWanted`) recorded in Garey and
Johnson's comment. As there, the instance format and its well-formedness are those of
CONSECUTIVE BLOCK MINIMIZATION (`ConsecutiveBlockMinimizationWanted`): the number `n` of
columns, the `m` rows (each a list of `n` entries, `true` for `1`), and `K`, with every row of
length `n` and `K` positive; and choosing the `K` columns of `B` and then a permutation of them
is choosing an injective map `f : Fin K → Fin n` (column `j` of the permuted `B` is column
`f j` of `A`). The entries equal to `b` of a row occur consecutively (`EntriesConsecutive`) when
every column between two columns holding `b` also holds `b`; the question asks this for each
row with `b = 1` or with `b = 0`. Garey and Johnson state `K` only as a positive integer; for
`K > n` there is no `m × K` submatrix, so such instances are no-instances, as in the parent.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **CIRCULAR ONES SUBMATRIX belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted circularOnesSubmatrix_mem_NP :
    circularOnesSubmatrixDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to CIRCULAR ONES SUBMATRIX.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR14], comment; Booth (1975). -/
public theorem_wanted satDec_polyManyOneRed_circularOnesSubmatrix :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec circularOnesSubmatrixDec

end MetaMathlibExt.Complexity.NPComplete.CircularOnesSubmatrix
