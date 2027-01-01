# Fourier transforms of three radial exponential profiles in three dimensions

For $a>0$ and $j=0,1,2$, let $u_j(x)=|x|^j e^{-a|x|}$ on $\mathbb R^3$ (with $u_0(0)=1$), where $|x|$, $x\cdot\xi$ and $dx$ are the Euclidean norm, dot product and Lebesgue measure. Write $k=|\xi|$ and $D=a^2+k^2$. With the angular-frequency convention $\widehat u(\xi)=(2\pi)^{-3}\int_{\mathbb R^3}e^{-ix\cdot\xi}u(x)\,dx$, the transforms are

$$\widehat u_0(\xi)=\frac{a}{\pi^2D^2},\qquad \widehat u_1(\xi)=\frac{3a^2-k^2}{\pi^2D^3},\qquad \widehat u_2(\xi)=\frac{12a(a^2-k^2)}{\pi^2D^4}.$$

These are ordinary absolutely convergent integrals at every frequency, including $k=0$.

## Depends on

- [Fourier integral at an inverse continuous character](fourier-integral.md)
- [Euclidean three-space](../../potential-theory/harmonic-extension-to-a-half-space/r3.md)

## Proof depends on

- [Change of variables to spherical coordinates](../../real-functions/multivariable-calculus/integration-in-several-variables/integral-comp-spherical-symm.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)

## Expansion

A good expansion links:

- the integral $\int_0^\infty r^me^{-zr}\,dr=m!/z^{m+1}$ for an integer $m\ge0$ and complex $z$ with $\operatorname{Re}z>0$, with absolute convergence;
- the invariance of Lebesgue measure on $\mathbb R^3$ under orthogonal maps;
- the reduction of the transform of a radial function on $\mathbb R^3$ to a one-dimensional sine integral (Ivrii, (5.2.A.8), p. 190).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=207), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Problems to §§5.1–5.2, Problem 8(e–g), printed p. 197, for the setting: the three radial profiles, with dimension three among the cases the problem allows. Example 5.2.A.4, (5.2.A.8), p. 190, for the normalization of the transform and the reduction of a radial transform to a one-dimensional sine integral, an ingredient of the derivation. The main result is derived here.
