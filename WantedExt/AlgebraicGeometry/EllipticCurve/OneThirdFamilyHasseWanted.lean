/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.EllipticCurve.LevelThreeModulus
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Factorial.Basic

namespace MetaMathlibExt

@[expose] public section

/-- **Homogeneous one-third polynomial.** For a prime `p`, `oneThirdFamilyPoly p` is the
homogeneous polynomial $F_λ = wy^2 + λwxy + λ^2w^2y - x^3$ in `MvPolynomial (Fin 3)`
over `Polynomial (ZMod p)`, with $w = X 0$, $x = X 1$, $y = X 2$ and $λ = Polynomial.X$.
It is the homogenization in $w$ of the affine Deuring curve
`WeierstrassCurve.deuringCurve λ (λ ^ 2)` (see
`MetaMathlibExt.oneThirdFamily_Δ_isElliptic_j` for its discriminant and smooth locus). -/
public noncomputable def oneThirdFamilyPoly (p : ℕ) [Fact p.Prime] :
    MvPolynomial (Fin 3) (Polynomial (ZMod p)) :=
  MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2
    + MvPolynomial.C Polynomial.X * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
    + MvPolynomial.C (Polynomial.X ^ 2) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2
    - MvPolynomial.X 1 ^ 3

/-- **Multinomial Hasse coefficient of the one-third family.** Let $p ≥ 5$ be prime (via
`Fact p.Prime`) and $m = ⌊p/3⌋ = p / 3$. For $F_λ$ = `oneThirdFamilyPoly p`, the coefficient
$h_p(λ) = [(wxy)^{p-1}]F_λ^{p-1}$ in $(ZMod p)[λ]$ is
$h_p(λ) = ∑_{n=0}^m ((3n)!/(n!)^3) λ^{p-1-n}$.
As a coefficient identity this holds for all parameter values; on the smooth locus
$λ ∉ \{0, 27\}$ it is the elliptic Hasse coefficient (cf.
`MetaMathlibExt.oneThirdFamily_Δ_isElliptic_j`).

Source: Keenan Monks, *On supersingular elliptic curves and hypergeometric functions*,
Involve **5** (2012), no. 1, 99–113,
<https://msp.org/involve/2012/5-1/involve-v5-n1-p11-p.pdf>, proof of Theorem 1.1,
pp. 104–105, through the reduction of the three binomial factors. -/
public theorem_wanted oneThirdFamily_hasseCoeff (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (oneThirdFamilyPoly p ^ (p - 1)).coeff
        (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => p - 1)
      = ∑ n ∈ Finset.range (p / 3 + 1),
        Polynomial.C (↑(Nat.factorial (3 * n)) / (↑(Nat.factorial n)) ^ 3 : ZMod p)
          * Polynomial.X ^ (p - 1 - n)

end

end MetaMathlibExt
