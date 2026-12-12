# Odd-index division-polynomial identity

Let $R$ be a commutative ring and let $\psi_n\in R[X,Y]$ be the [division polynomials](weierstrass-division-polynomials.md) of a fixed Weierstrass equation over $R$. For every integer $m$,

$$
\psi_{2m+1}
 = \psi_{m+2}\psi_m^{\,3}-\psi_{m-1}\psi_{m+1}^{\,3}.
$$

## Sources

- Mathlib, [`WeierstrassCurve.ψ_odd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/DivisionPolynomial/Basic.lean#L434-L436).
