# Phase removal and strict radial slope separation

Fix a known annulus $0\lt R_0\lt r\lt R_1$ with a fixed angular origin and orientation. Write $y=\log(r/R_0)$, $L=\log(R_1/R_0)$ and use primes for derivatives in $y$, one-sided at the endpoints. Assume that in the orthonormal frame $(e_r,e_\theta)$ the conductivity is

$$
K(y)=\begin{pmatrix}a(y)&c(y)\\c(y)&b(y)\end{pmatrix},
\qquad a>0,\qquad ab-c^2>0,
$$

with real smooth entries on $[0,L]$. For the labeled integers $1\le n\lt m$, let $u_j$ for $j=n,m$ solve the source-free steady equation $\operatorname{div}(K\nabla u_j)=0$ with

$$
u_j(R_1,\theta)=\cos(j\theta),\qquad
\nu\cdot K\nabla u_j+\alpha u_j=0\quad(r=R_0),
$$

where $\nu=-e_r$ is the inner outward normal and $\alpha\ge 0$ is constant. Measure the complex spatial profile

$$
F_j(y)=\frac1\pi\int_0^{2\pi}u_j(R_0e^y,\theta)e^{-ij\theta}\,d\theta.
$$

Put $\eta=c/a$, $p=a'/a$, $q=b/a-\eta^2$ and $\rho=\alpha R_0/a(0)$. Then

$$
F_j(y)=\exp\!\left(ij\int_y^L\eta(s)\,ds\right)H_j(y),
$$

where $H_j=|F_j|$ is positive and smooth on $[0,L]$ and satisfies

$$
H_j''+pH_j'=j^2qH_j,\qquad H_j'(0)=\rho H_j(0),\qquad H_j(L)=1.
$$

For $0\lt y\le L$ one has $H_j'(y)>0$. Define

$$
w_j=\frac{H_j'}{j^2 H_j},\qquad \Delta=w_n-w_m.
$$

Then $\Delta(y)>0$ for $0\lt y\le L$. At an insulated inner circle ($\alpha=0$) the zero is exactly cubic:

$$
\Delta(y)=\frac{(m^2-n^2)q(0)^2}{3}\,y^3+O(y^4)\qquad(y\downarrow0).
$$

## Depends on

- [Anisotropic Fourier law of heat conduction](../../../../../Physics/thermodynamics-and-heat-transfer/linear-irreversible-transport-and-onsager/anisotropic-fourier-heat-conduction-and-entropy-production.md), for the conductivity convention.
- [Regular Sturm–Liouville equation](regular-equation.md)
- [A derivative vector at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [A derivative vector within a set](../../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/derivative-vector-within-a-set.md)

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Divergence theorem up to the boundary](../../../../potential-theory/green-s-identities-and-green-s-functions/divergence-theorem-up-to-the-boundary.md)
- [Derivative of the complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Uniqueness for scalar linear equations through an integrating factor](../../../linear-systems-and-fundamental-matrices/eq-on-icc-of-has-deriv-within-at-linear.md)
- [Taylor's theorem with the Lagrange remainder](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Sources

The tensor and Robin contact are model hypotheses. The phase reduction and slope separation are derived here.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §1.4, Example 1.4.5, (1.4.10)–(1.4.11), printed pp. 18–19, for scalar heat flux and its balance law (not read; unverified); §6.4.1, (6.4.1), (6.4.3)–(6.4.9), printed pp. 226–227, for the isotropic polar equation and separated modes, with the remark on two annulus boundaries on printed p. 228 (not read; unverified).
