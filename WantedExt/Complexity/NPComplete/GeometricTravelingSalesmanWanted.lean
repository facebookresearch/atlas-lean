/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# GEOMETRIC TRAVELING SALESMAN is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND23] GEOMETRIC TRAVELING SALESMAN;
C. H. Papadimitriou, "The Euclidean travelling salesman problem is NP-complete", Theoretical
Computer Science 4 (1977), 237-244, doi:10.1016/0304-3975(77)90012-3;
M. R. Garey, R. L. Graham and D. S. Johnson, "Some NP-complete geometric problems", Proc.
8th Annual ACM Symposium on Theory of Computing (1976), 10-22, doi:10.1145/800113.803626.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesmanDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman

/-!
# GEOMETRIC TRAVELING SALESMAN is NP-complete

Given a set `P ⊆ Z × Z` of points in the plane and a positive integer `B`, is there a tour
of length `B` or less for the TRAVELING SALESMAN instance with `C = P` and
`d((x₁, y₁), (x₂, y₂))` equal to the discretized Euclidean distance
`⌈((x₁ - x₂)² + (y₁ - y₂)²)^(1/2)⌉`?

Each coordinate is an integer given as a pair `(p, q)` of naturals standing for `p - q`.
`P` is a nonempty list of distinct points. A tour is a permutation of the `m` points, given
as a list of their positions; its length is the sum of the distances between consecutive
points, including the return from the last point to the first, as in TRAVELING SALESMAN.
The distance is `Nat.ceil` of `Real.sqrt` of the integer `(x₁ - x₂)² + (y₁ - y₂)²`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **GEOMETRIC TRAVELING SALESMAN belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted geometricTravelingSalesman_mem_NP :
    geometricTravelingSalesmanDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to GEOMETRIC TRAVELING SALESMAN.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND23]; Papadimitriou (1977);
Garey, Graham and Johnson (1976). -/
public theorem_wanted satDec_polyManyOneRed_geometricTravelingSalesman :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec geometricTravelingSalesmanDec

end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman
