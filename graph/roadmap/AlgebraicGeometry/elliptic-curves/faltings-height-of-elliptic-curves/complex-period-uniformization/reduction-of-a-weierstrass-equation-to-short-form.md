# Reduction of a Weierstrass equation to short form

Let $R$ be a commutative ring in which $2$ and $3$ are invertible. For every Weierstrass equation $W$ over $R$ there is a variable change $C=(u,r,s,t)$, with $u$ a unit and $r,s,t\in R$, such that the coefficients $a'_1,a'_2,a'_3$ of $C\cdot W$ all vanish. Here the substitution is $x=u^2x'+r$, $y=u^3y'+u^2sx'+t$. No condition on the discriminant is required.

## Sources

- Mathlib, [`WeierstrassCurve.exists_variableChange_isShortNF`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/NormalForms.lean#L257-L272), `Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms`, with `IsShortNF` on lines 182–185.
