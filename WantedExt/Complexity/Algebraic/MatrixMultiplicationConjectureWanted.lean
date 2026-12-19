/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.Algebraic.RectangularCircuitExponent

/-!
# Conjecture that the matrix multiplication exponent equals two

Records the classical conjecture `∀ F [Field F], squareMatrixMultiplicationCircuitExponent F = 2`
(optimization constant `15a`) as a `theorem_wanted` target.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.MatrixMultiplicationConjectureWanted

open Cslib.Complexity.Algebraic

universe u

/-- **Conjecture that the square matrix multiplication exponent equals two.** For every field $F$,
the square matrix multiplication exponent $\omega(F)$ in the arithmetic-circuit model
(`squareMatrixMultiplicationCircuitExponent F`, taken in `ENNReal`) equals $2$.

The lower bound `2 ≤ squareMatrixMultiplicationCircuitExponent F` is proved in
`CSLibExt.Complexity.Algebraic.RectangularCircuitExponent`. Over every infinite field, the proved
theorem
`Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted.squareOperationRankBridge`
(in `CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBounds`) equates this
arithmetic-circuit exponent with the tensor-rank exponent. Schönhage (1981) showed that the
classical tensor-rank exponent depends only on the characteristic of $F$; this target quantifies
over all fields $F$ in the arithmetic-circuit model.
As of 13 December 2026, *Optimization Constants in Mathematics* (constant 15a, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`) records the published upper bound
$2.371339$ (Alman, Duan, Vassilevska Williams, Xu, Xu and Zhou, SODA 2025) and the preprint upper
bound $2.371177$ (Dupont, Eisenberger et al., arXiv:2608.16884, 2026), notes that $2$ has long
been conjectured sharp, and also records an unrefereed 2026 preprint (OpenAI, *The matrix
multiplication exponent is nine fourths*, with a Lean formalization) claiming $\omega = 9/4$
over every field, which would refute $\omega = 2$ if confirmed. This `theorem_wanted` target
neither proves nor assumes the conjecture.

Source: V. Strassen, *Gaussian elimination is not optimal*, Numerische Mathematik **13** (1969),
354–356; A. Schönhage, *Partial and total matrix multiplication*, SIAM J. Comput. **10** (1981),
434–455; P. Bürgisser, M. Clausen and M. A. Shokrollahi, *Algebraic Complexity Theory*,
Springer (1997), Chapter 15; J. Alman, R. Duan, V. Vassilevska Williams, Y. Xu, Z. Xu and
R. Zhou, *More asymmetry yields faster matrix multiplication*, SODA 2025, 2005–2039,
arXiv:2404.16349; E. Dupont et al., *Improving the matrix multiplication exponent with modern
optimization and AlphaEvolve*, arXiv:2608.16884 (2026, preprint); OpenAI, *The matrix
multiplication exponent is nine fourths* (unrefereed preprint and Lean formalization, 2026),
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean; D. Davis,
P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics* (2026), constant
15a at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/15a.md. -/
public theorem_wanted omegaEqualsTwoConjecture_holds :
    ∀ (F : Type u) [Field F], squareMatrixMultiplicationCircuitExponent F = 2

end Cslib.Complexity.Algebraic.MatrixMultiplicationConjectureWanted
