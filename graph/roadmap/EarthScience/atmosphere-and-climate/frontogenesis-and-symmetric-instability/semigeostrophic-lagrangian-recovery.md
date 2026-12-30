# Recovering a physical particle flow from the dual flow

Let $\Omega\subset\mathbb R^3$ be open, bounded, convex and of volume one, with closure inside a ball on which the initial modified pressure $P_0$ is bounded and convex. Suppose $(\nabla P_0)_\#(\mathcal L^3|_\Omega)=\nu_0\,dX$ for a compactly supported density in $L^p(\mathbb R^3)$ with $1<p<\infty$.

For each $T>0$, take the [dual solution constructed by time stepping](semigeostrophic-pressure-existence.md) and its [volume-preserving dual flow](semigeostrophic-dual-flow.md) $\Phi$. Let $P_t^*(X)=\sup_{x\in\Omega}(x\cdot X-P_t(x))$. The particle map given for each $0\le t<T$ and almost every $x\in\Omega$ by

$$
 F_t(x)=\nabla P_t^*\big(\Phi_t(\nabla P_0(x))\big)
$$

has a Borel representative with values in $\Omega$ for which $(P,F)$ is a [weak Lagrangian solution](semigeostrophic-lagrangian-solution.md) for every $1\le r<\infty$.

Moreover, $Z(t,x)=\nabla P_t(F_t(x))$ belongs, as a function of time, to $W^{1,\infty}(0,T;\mathbb R^3)$ for almost every $x$. With $J(a_1,a_2,a_3)=(-a_2,a_1,0)$,

$$
\partial_t Z(t,x)=J(Z(t,x)-F_t(x))\quad\text{for almost every }(t,x),
\qquad Z(0,x)=\nabla P_0(x)\quad\text{for almost every }x.
$$

## Depends on

- [Dual existence from an initial pressure](semigeostrophic-pressure-existence.md)
- [Volume-preserving dual flow](semigeostrophic-dual-flow.md)
- [Weak Lagrangian solution](semigeostrophic-lagrangian-solution.md)

## Proof depends on

- [Polar factorization and inversion by the conjugate gradient](../../../MeasureTheory/optimal-transport/geometric-and-dynamic-optimal-transport/brenier-polar-factorization-vector-fields.md)
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- M. Cullen and M. Feldman, [*Lagrangian solutions of semigeostrophic equations in physical space*](https://people.math.wisc.edu/~mfeldman2/lpubl/cullen-feldman.pdf), SIAM J. Math. Anal. 37 (2006), 1371–1395, author's copy of 20 April 2005, Theorem 2.2 and (2.43), p. 9, and §2.4, (2.71), Lemma 2.12 and Propositions 2.13–2.15, in the convex, unit-volume case.
