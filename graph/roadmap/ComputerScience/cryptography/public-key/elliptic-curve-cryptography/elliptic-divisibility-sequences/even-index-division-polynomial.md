# Even-index division-polynomial identity

Let $R$ be a commutative ring and let $\psi_n\in R[X,Y]$ be the [division polynomials](weierstrass-division-polynomials.md) of a fixed Weierstrass equation over $R$. For every integer $m$,

$$
\psi_{2m}\psi_2
 = \psi_{m-1}^{\,2}\psi_m\psi_{m+2}
   -\psi_{m-2}\psi_m\psi_{m+1}^{\,2}.
$$

This is a polynomial identity; it does not assume that $\psi_2$ can be inverted.

## Sources

- Mathlib, [`WeierstrassCurve.ψ_even`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/DivisionPolynomial/Basic.lean#L430-L432).
