/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# QUADRATIC DIOPHANTINE EQUATIONS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [AN8] QUADRATIC DIOPHANTINE EQUATIONS;
K. L. Manders and L. M. Adleman, "NP-complete decision problems for binary quadratics",
Journal of Computer and System Sciences 16 (1978), 168-184,
doi:10.1016/0022-0000(78)90044-2.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.QuadraticDiophantineEquationsDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticDiophantineEquations

/-!
# QUADRATIC DIOPHANTINE EQUATIONS is NP-complete

Given positive integers `a`, `b` and `c`, are there positive integers `x` and `y` such that
`a x² + b y = c`?

Numbers use the canonical binary encoding (the problem is NP-complete in the weak sense:
trying every `x ≤ √(c / a)` is pseudo-polynomial).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **QUADRATIC DIOPHANTINE EQUATIONS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted quadraticDiophantineEquations_mem_NP :
    quadraticDiophantineEquationsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to QUADRATIC DIOPHANTINE EQUATIONS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the positive-integer target: Garey and Johnson (1979), [AN8]; see also P. E. Dunne, COMP202
Assignment 1 (University of Liverpool, 1999–2000), problem 11. Manders and Adleman (1978; report
ERL-M615, §2, Theorem 1) treat natural-number solutions. -/
public theorem_wanted satDec_polyManyOneRed_quadraticDiophantineEquations :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec quadraticDiophantineEquationsDec

end MetaMathlibExt.Complexity.NPComplete.QuadraticDiophantineEquations
