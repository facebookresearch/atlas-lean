# Two integral formulas for the discriminant slope

Use the canonical solutions and matrix entries $a,b,d,e$ of the weighted periodic equation, and abbreviate $c=c(z,x)$ and $s=s(z,x)$. The spectral derivative of the half-trace is

$$\dot\Delta(z)=\frac12\int_0^\ell\bigl(d\,s^2+(a-e)sc-b\,c^2\bigr)r\,dx.$$

There is also a factorized version wherever $b=s(z,\ell)\ne0$. Let $\rho_\pm$ be the two roots of $\rho^2-2\Delta(z)\rho+1=0$, with multiplicities, and define the solutions normalized at zero by $u_\pm=c+[(\rho_\pm-a)/b]s$. Then

$$\dot\Delta(z)=-\frac b2\int_0^\ell u_+(z,x)u_-(z,x)r(x)\,dx.$$

The first formula does not divide by $b$ and also applies where this normalization fails.

## Depends on

- [Half-trace for a weighted periodic equation](half-trace-for-a-weighted-periodic-equation.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Eigenvalues of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Proof depends on

- [Entire dependence of the principal matrix on the spectral parameter](../../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/entire-principal-matrix.md)
- [Spectral derivative in the endpoint Wronskian](spectral-derivative-in-the-endpoint-wronskian.md): apply the bilinear identity to the four ordered pairs of canonical solutions, differentiating the first column of each pair.
- [Liouville's formula for the principal matrix solution](../../linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md): for real spectral parameter the weighted Cauchy system is real and trace zero, so its one-period determinant is one.
- [Identity theorem for analytic functions](../../../complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md): extend the determinant identity $ae-bd=1$ from the real axis to all complex parameters.
- [Viète’s formulas for a product of linear factors](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/vieta.md): use the sum and product of the two multipliers, counting a repeated root twice.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=189), AMS Graduate Studies in Mathematics 140, §5.6, p. 176, (5.113)–(5.118); Lemma 5.30, p. 178, both forms of (5.123) and the proof after (5.124). See also §5.3, Lemma 5.7, p. 153, and (5.47)–(5.48), p. 154.
