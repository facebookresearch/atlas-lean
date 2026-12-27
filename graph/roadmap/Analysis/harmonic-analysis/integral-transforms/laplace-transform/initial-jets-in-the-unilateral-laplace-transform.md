# Initial jets in the unilateral Laplace transform

Let $n\ge2$ be an integer and $u\in C^n([0,\infty);\mathbb C)$, with derivatives at zero taken from the right. Suppose $|u^{(j)}(t)|\le M e^{at}$ for $0\le j\le n$ and $t\ge0$, where $M\ge0$ and $a\in\mathbb R$. The first $n$ initial values are the coefficients of the polynomial

$$
B_n(p)=\sum_{j=0}^{n-1}u^{(j)}(0+)\,p^{n-1-j}.
$$

For $\operatorname{Re}p>a$, this polynomial is exactly the correction in the one-sided Laplace transform:

$$
\mathcal L[u^{(n)}](p)=p^n\mathcal L[u](p)-B_n(p).
$$

The same coefficients describe the boundary term in physical space. Here a distribution is a continuous complex-linear functional on the smooth compactly supported complex-valued test functions $\varphi$ on $\mathbb R$, and a locally integrable function $f$ acts by $\varphi\mapsto\int f\varphi$. Write $E$ for extension by zero from the positive half-line, $D$ for distributional differentiation on $\mathbb R$, given by $(DT)(\varphi)=-T(\varphi')$, and $\delta_0$ for the unit point mass at zero, $\delta_0(\varphi)=\varphi(0)$. Then

$$
D^n(Eu)-E(u^{(n)})=B_n(D)\delta_0=\sum_{j=0}^{n-1}u^{(j)}(0+)\,D^{n-1-j}\delta_0.
$$

In particular, the discrepancies $p^n\mathcal L[u](p)-\mathcal L[u^{(n)}](p)$ at any $n$ distinct points of the half-plane determine all $n$ initial values. They are all zero exactly when $D^n(Eu)=E(u^{(n)})$, equivalently when $u(0+),\ldots,u^{(n-1)}(0+)$ are all zero.

## Depends on

- [The one-sided Laplace transform](laplace.md): here $\mathcal L[v](p)=\int_0^\infty e^{-pt}v(t)\,dt$ is an absolutely convergent integral on the stated half-plane; the assigned value at the single point $t=0$ does not change it.
- [Complex Distribution](../../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/subanalytic-sheaves-and-tempered-distributions/tempered-distribution-section-models/complex-distribution.md): the distributions on $\mathbb R$ in which $Eu$, $E(u^{(n)})$ and the boundary term are read.
- [Distribution Derivative](../../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/subanalytic-sheaves-and-tempered-distributions/tempered-distribution-section-models/distribution-derivative.md): the distributional derivative $D$.

## Proof depends on

- [Convergence of the Laplace transform under an exponential bound](laplace-convergent-of-norm-le-exp.md)
- [Laplace transform of a derivative](laplace-transform-of-a-derivative.md)
- [The full derivative of a distribution](../../../distributions/distributional-derivatives/exists-fderiv-distribution.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)

## Expansion

A good expansion links:

- [Convergence of the Laplace transform under an exponential bound](laplace-convergent-of-norm-le-exp.md) and [Laplace transform of a derivative](laplace-transform-of-a-derivative.md), iterated $n$ times for the transform identity;
- the jump formula $D(Ev)=E(v')+v(0)\,\delta_0$ for $v$ continuously differentiable on $[0,\infty)$ (no page yet);
- linear independence of $\delta_0,D\delta_0,\ldots,D^{n-1}\delta_0$ as distributions on $\mathbb R$ (no page yet);
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md), for recovering $B_n$ from its values at $n$ distinct points.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=203), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 5.2.B, “Laplace transform,” (5.2.B.10), printed p. 193, for the extension by zero from the half-line and the point mass at zero.

- G. Doetsch, *Theorie und Anwendung der Laplace-Transformation* (1937; Dover edition, 1943), Chapter 8, §3, no. 1, rule IIIν, p. 153: the transform of the higher derivative includes the initial right-hand traces. For the first-order distributional jump of the zero extension see Ivrii, (5.2.B.10), printed p. 193; repeated differentiation gives the higher-order boundary terms.

The extension to the entire stated convergence half-plane, the recovery of the traces from discrepancies at distinct sampling points and the three equivalent tests are derived here.
