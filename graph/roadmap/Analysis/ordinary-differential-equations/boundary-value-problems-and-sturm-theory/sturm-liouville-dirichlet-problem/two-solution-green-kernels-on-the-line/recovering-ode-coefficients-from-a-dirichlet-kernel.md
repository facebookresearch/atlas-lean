# Recovering two ODE coefficients from one Dirichlet Green kernel

Let $Lu=u''+p(x)u'+q(x)u$ have continuous real coefficients on $[a,b]$. Suppose the only solution of $Lu=0$ vanishing at both ends is zero. Use the classical Dirichlet Green function $G$ of $L$ on $[a,b]$ (the case of leading coefficient $1$, with $[a,b]$ in place of $[0,1]$), with the convention $u(x)=\int_a^b G(x,y)f(y)\,dy$ solves $Lu=f$ with those zero endpoint values. The integral in $y$ is taken with ordinary Lebesgue measure, not an integrating-factor weight. Then

$$
G(x,y)=\exp\!\left(-\int_y^x p(t)\,dt\right)G(y,x).
$$

At every interior $x$ there exists an interior $y\ne x$ with $G(x,y)\ne0$. Keeping such a $y$ fixed, one recovers **both** coefficients at $x$ from the same kernel:

$$
p(x)=-\frac{d}{dx}\log\!\left(\frac{G(x,y)}{G(y,x)}\right),\qquad
q(x)=-\frac{\partial_1^2G(x,y)+p(x)\partial_1G(x,y)}{G(x,y)}.
$$

The ratio is positive even when the kernel values are negative. There is no hypothesis that $G(x,x)$ be nonzero. In particular the unweighted kernel is symmetric everywhere if and only if $p$ vanishes identically.

## Depends on

- [Classical Green function for a second-order Dirichlet problem](../green-functions-for-dirichlet-problems/classical-dirichlet-green-function.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Wronskian](../../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md)
- [Independence of solutions vanishing at opposite endpoints](../green-functions-for-dirichlet-problems/independence-at-opposite-endpoints.md)
- [Nonvanishing of the Wronskian of independent solutions](../green-functions-for-dirichlet-problems/nonvanishing-wronskian-of-solutions.md)
- [Two-solution formula for the Dirichlet Green function](../green-functions-for-dirichlet-problems/two-solution-dirichlet-green-formula.md)
- [Abel’s identity for solutions of a scalar linear equation](../../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/abel-identity-for-scalar-solutions.md)

## Expansion

A good expansion links:

- A page stating the transpose identity $G(x,y)\,W(y)=G(y,x)\,W(x)$ for the Dirichlet Green function of $L$ on $[a,b]$, where $W=\varphi\psi'-\varphi'\psi$ is the Wronskian of the solutions $\varphi$ and $\psi$ of $Lu=0$ with $\varphi(a)=0$ and $\psi(b)=0$.
- A page stating that, for every interior $x$, some interior $y\ne x$ has $G(x,y)\ne0$.
- A page stating that, for fixed interior $y$, $p(x)=-\frac{d}{dx}\log\big(G(x,y)/G(y,x)\big)$ at every interior $x\ne y$ with $G(x,y)\ne0$.
- A page stating that, for fixed $y$, $x\mapsto G(x,y)$ solves $Lu=0$ on each side of $y$, which gives the formula for $q(x)$ wherever $G(x,y)\ne0$.
- A page stating that the Dirichlet Green function of $L$ is symmetric if and only if $p$ vanishes identically.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=249), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 6.A, (6.A.1)–(6.A.3), printed p. 239; (6.A.12)–(6.A.17), pp. 240–241, for the setting: the second-order linear equation, the Wronskian of two solutions, and the Dirichlet problem with its Green kernel.

The main result is derived here.
