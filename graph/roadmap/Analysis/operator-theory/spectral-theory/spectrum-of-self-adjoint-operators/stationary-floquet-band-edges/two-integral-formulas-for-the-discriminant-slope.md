# Two integral formulas for the discriminant slope

Use the canonical solutions and matrix entries $a,b,d,e$ of the weighted periodic equation, and abbreviate $c=c(z,x)$ and $s=s(z,x)$. The spectral derivative of the half-trace is

$$\dot\Delta(z)=\frac12\int_0^\ell\bigl(d\,s^2+(a-e)sc-b\,c^2\bigr)r\,dx.$$

There is also a factorized version wherever $b=s(z,\ell)\ne0$. Let $\rho_\pm$ be the two roots of $\rho^2-2\Delta(z)\rho+1=0$, with multiplicities, and define the solutions normalized at zero by $u_\pm=c+[(\rho_\pm-a)/b]s$. Then

$$\dot\Delta(z)=-\frac b2\int_0^\ell u_+(z,x)u_-(z,x)r(x)\,dx.$$

The first formula does not divide by $b$ and also applies where this normalization fails.

## Depends on

- [Half-trace for a weighted periodic equation](half-trace-for-a-weighted-periodic-equation.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Eigenvalues of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Proof depends on

- [Spectral derivative in the endpoint Wronskian](spectral-derivative-in-the-endpoint-wronskian.md)
- [Liouville's formula for the principal matrix solution](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md): the trace-zero first-order system on $(y,py^{\prime})$ gives $ae-bd=1$.

## Expansion

Attach the evaluation of the endpoint Wronskians on the two normalized multiplier solutions in the proof of Lemma 5.30, and the extension of the denominator-free expression through exceptional energies, pp. 176–179.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=189), AMS Graduate Studies in Mathematics 140, §5.6, p. 176, (5.113)–(5.118); Lemma 5.30, p. 178, both forms of (5.123) and the proof after (5.124).
