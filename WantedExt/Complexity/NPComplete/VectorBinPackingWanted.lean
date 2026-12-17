/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# VECTOR BIN PACKING is NP-complete

Source:
G. J. Woeginger, "There is no asymptotic PTAS for two-dimensional vector packing", Information
Processing Letters 64 (1997), 293-297, doi:10.1016/S0020-0190(97)00179-8 (problem statement:
"the input consists of a list L of vectors in [0, 1]^d. The goal is to partition the vectors in
L into the minimum number of subsets, such that in every subset the sum of all vectors is at
most one in every coordinate"; "The vector packing problem is easily seen to be NP-complete,
since it contains classical bin packing as a special case");
M. R. Garey, R. L. Graham, D. S. Johnson and A. C.-C. Yao, "Resource constrained scheduling as
generalized bin packing", Journal of Combinatorial Theory, Series A 21 (1976), 257-298,
doi:10.1016/0097-3165(76)90001-7 (the model);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SR1] BIN PACKING (the case `d = 1`).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.VectorBinPackingDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.VectorBinPacking

/-!
# VECTOR BIN PACKING is NP-complete

INSTANCE: a dimension `d ≥ 2`, a list of `n` items, each a vector `v_j ∈ [0, 1]^d` with rational
coordinates, and a positive integer `K`. QUESTION: can the items be partitioned into `K` bins
(disjoint, possibly empty sets) such that in every bin the sum of the vectors is at most `1` in
every coordinate?

The `d`-dimensional vector packing problem of Garey, Graham, Johnson and Yao, in Woeginger's
wording, as a decision problem with the number `K` of bins in the instance. A partition into
`K` bins is an assignment `σ` of every item to one of the bins `0, …, K - 1`. Each coordinate is
a rational number written as a pair `(p, q)` of naturals with `q > 0`, denoting `p / q`;
`p ≤ q` makes it lie in `[0, 1]`. The dimension `d` is part of the instance (every item lists
its `d` coordinates); the problem is NP-complete already for `d = 2`, and in the strong sense:
BIN PACKING with capacity `B` and sizes `s(u) ≤ B` is the case of the vectors `(s(u) / B, 0)`
(an item larger than `B` makes a BIN PACKING instance a no-instance).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **VECTOR BIN PACKING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted vectorBinPacking_mem_NP :
    vectorBinPackingDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to VECTOR BIN PACKING.** The reduction is polynomial-time and preserves the
decision on every bit string.

Woeginger (1997) for the vector-packing model; for explicit hardness with a bin-count threshold in
dimension two, see A. Ray, *There is no APTAS for 2-dimensional vector bin packing: Revisited*,
arXiv:2104.13362v2, §2, Lemma 5 and proof of Theorem 6. Garey and Johnson (1979), [SR1], concerns
scalar bin packing. -/
public theorem_wanted satDec_polyManyOneRed_vectorBinPacking :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec vectorBinPackingDec

end MetaMathlibExt.Complexity.NPComplete.VectorBinPacking
