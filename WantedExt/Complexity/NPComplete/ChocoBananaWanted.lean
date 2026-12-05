/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CHOCO BANANA is NP-complete

Source:
C. Iwamoto and T. Tokunaga, "Choco Banana is NP-complete", IEICE Transactions on Fundamentals
of Electronics, Communications and Computer Sciences E107-A(9) (2024), 1488-1491,
doi:10.1587/transfun.2023DML0001.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChocoBananaDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChocoBanana

/-!
# CHOCO BANANA is NP-complete

INSTANCE: a rectangular grid of cells, where some of the cells contain a positive number.
QUESTION: can some of the cells be painted black, the others white, so that
(1) each set of connected black cells forms a rectangle area,
(2) each set of connected white cells does not form a rectangle area (squares included), and
(3) each number equals the number of cells of the connected area containing it?

A connected area is a maximal set of same-colored cells connected through orthogonally
adjacent same-colored cells. The grid with `h` rows and `w` columns is Mathlib's grid graph
`pathGraph h □ pathGraph w` on `Fin h × Fin w`; keeping only its edges between cells of the same
color gives `areaGraph`, whose connected components are the connected areas.

The instance lists the rows of the grid, top to bottom; entry `0` is a cell without a number
and an entry `n ≥ 1` is a cell containing the number `n`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **CHOCO BANANA belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted chocoBanana_mem_NP :
    chocoBananaDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to CHOCO BANANA.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Iwamoto and Tokunaga (2024), Theorem 1. -/
public theorem_wanted satDec_polyManyOneRed_chocoBanana :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chocoBananaDec

end MetaMathlibExt.Complexity.NPComplete.ChocoBanana
