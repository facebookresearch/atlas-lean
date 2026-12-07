/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.TruncatedLogDiscriminantPrimePower
public import MathlibExt.NumberTheory.TruncatedLogResultantPos
public import MathlibExt.NumberTheory.TruncatedLogResultantPrimePower
public import MathlibExt.NumberTheory.TruncatedLogDiscriminantFinitePrimesIsSquareDiscrTruncatedLog

/-!
# Discriminants of truncated logarithmic polynomials

Statements from Cullinan and Gajek-Leonard, *On the Discriminants of Truncated
Logarithmic Polynomials*, INTEGERS 25 (2025), Article A39 (arXiv:2401.14138).
`F_n(x) = 1 + x + x²/2 + ⋯ + xⁿ/n`, `L_n = lcm(1, …, n)`, `F̃_n = L_n F_n ∈ ℤ[x]`,
and `𝒫_n = ∏ F̃_n(θ)` over the roots `θ` of `F_n' = 1 + x + ⋯ + x^{n-1}` (the
source's Equation (5)), here the resultant `Res(1 + x + ⋯ + x^{n-1}, F̃_n)`; by
`Polynomial.resultant_eq_prod_eval` this is that product, since
`1 + x + ⋯ + x^{n-1}` is monic. The discriminant is Mathlib's
`Polynomial.discr`. "Not in `ℚ^{×2}`" is stated as `¬ IsSquare`; the two agree
because these discriminants are nonzero.
-/

namespace MetaMathlibExt

@[expose] public section

open Polynomial

/-- **Resultant product at $n = 1$.** The resultant product satisfies $\mathcal{P}_1 = 1$; it is an
empty product.

Source: Cullinan and Gajek-Leonard, *On the Discriminants of Truncated
Logarithmic Polynomials*, INTEGERS 25 (2025), Article A39, Equation (5). -/
public theorem truncatedLogResultantProduct_one : truncatedLogResultantProduct 1 = 1 := by
  simp [truncatedLogResultantProduct]

end

end MetaMathlibExt
