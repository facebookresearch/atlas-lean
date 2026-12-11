/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# QUADRATIC PROGRAMMING is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [MP2] QUADRATIC PROGRAMMING;
S. Sahni, "Computationally related problems", SIAM Journal on Computing 3 (1974), 262-279,
doi:10.1137/0203021 (NP-hardness);
S. A. Vavasis, "Quadratic programming is in NP", Information Processing Letters 36 (1990),
73-77, doi:10.1016/0020-0190(90)90100-C (membership in NP).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.QuadraticProgrammingDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming

/-!
# QUADRATIC PROGRAMMING is NP-complete

Given a finite set `X` of pairs `(x, b)`, where `x` is an `m`-tuple of rational numbers and `b`
is a rational number, two `m`-tuples `c` and `d` of rational numbers, and a rational number `B`,
is there an `m`-tuple `y` of rational numbers such that `x · y ≤ b` for all `(x, b) ∈ X` and
`∑ᵢ (cᵢ yᵢ² + dᵢ yᵢ) ≥ B`?

A rational number is encoded as `((p, q), r)` with value `(p - q) / r` and `r > 0`
(`WellFormed`): an integer numerator as a pair of naturals `(positive part, negative part)`,
as in `ZeroOneILPWanted`, over a positive denominator. All numbers use the canonical binary
encoding.

Garey and Johnson record the problem as NP-hard and not known to be in NP; Vavasis (1990)
proved membership in NP, so it is NP-complete.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **QUADRATIC PROGRAMMING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted quadraticProgramming_mem_NP :
    quadraticProgrammingDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to QUADRATIC PROGRAMMING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MP2]; Sahni (1974); Vavasis
(1990). -/
public theorem_wanted satDec_polyManyOneRed_quadraticProgramming :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec quadraticProgrammingDec

end MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming
