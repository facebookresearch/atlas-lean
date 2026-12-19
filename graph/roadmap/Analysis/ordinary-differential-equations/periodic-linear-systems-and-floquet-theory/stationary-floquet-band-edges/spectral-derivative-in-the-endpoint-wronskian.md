# Spectral derivative in the endpoint Wronskian

Let $u(z,x)$ and $v(z,x)$ be smooth solution families of the same periodic weighted equation $-(py')'+qy=zry$, holomorphic in $z$. With the weighted Wronskian in the indicated order,

$$W_\ell(\dot u,v)-W_0(\dot u,v)=\int_0^\ell u(z,x)v(z,x)r(x)\,dx.$$

The dot differentiates the **first** solution in the spectral parameter. The integrand is bilinear; it has no complex conjugation.

## Depends on

- [Half-trace for a weighted periodic equation](half-trace-for-a-weighted-periodic-equation.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

Attach the two-parameter identity $W_x(u(z_0),v(z))\,{}^{\prime}=(z_0-z)ru(z_0)v(z)$ and the subtraction of the constant same-parameter Wronskian before taking the quotient in (5.124), p. 178.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=189), AMS Graduate Studies in Mathematics 140, §5.6, Lemma 5.30, p. 178, identity (5.124) and its preceding difference quotient.
