/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# QUADRATIC CONGRUENCES with a factored modulus is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [AN1] QUADRATIC CONGRUENCES, p. 249
(comment: "Remains NP-complete even if the instance includes a prime factorization of b and
solutions to the congruence modulo all prime powers occurring in the factorization.");
K. L. Manders and L. M. Adleman, "NP-complete decision problems for binary
quadratics", Journal of Computer and System Sciences 16 (1978), 168-184,
doi:10.1016/0022-0000(78)90044-2, Theorem 2 and the remark after it.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.QuadraticCongruencesFactoredDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticCongruencesFactored

/-!
# QUADRATIC CONGRUENCES with a factored modulus is NP-complete

QUADRATIC CONGRUENCES ([AN1], `QuadraticCongruencesDefs`) with extra information in the
instance. INSTANCE: positive integers `a`, `b` and `c`, a prime factorization
`b = p₁^{e₁} ⋯ p_r^{e_r}` of `b`, and, for each prime power `p_k^{e_k}` of the factorization,
the solutions of the congruence `x² ≡ a (mod p_k^{e_k})`. QUESTION: is there a positive integer
`x < c` such that `x² ≡ a (mod b)`?

The question is that of `QuadraticCongruencesDefs` on `(a, b, c)`. The factorization is a
list of entries `(p, e, S)`, one per prime: the primes are distinct, the exponents positive, the
product of the prime powers is `b`, and `S` lists, without repetition, every residue
`0 ≤ y < p^e` with `y² ≡ a (mod p^e)`. The numbers use the canonical binary encoding; the
problem is NP-complete in the weak sense.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **QUADRATIC CONGRUENCES with a factored modulus belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted quadraticCongruencesFactored_mem_NP :
    quadraticCongruencesFactoredDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to QUADRATIC CONGRUENCES with a factored modulus.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [AN1], comment; Manders and
Adleman (1978). -/
public theorem_wanted satDec_polyManyOneRed_quadraticCongruencesFactored :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec quadraticCongruencesFactoredDec

end MetaMathlibExt.Complexity.NPComplete.QuadraticCongruencesFactored
