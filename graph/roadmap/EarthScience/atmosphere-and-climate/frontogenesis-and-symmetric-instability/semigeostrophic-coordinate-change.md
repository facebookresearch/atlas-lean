# Smooth change between physical and geostrophic coordinates

Let $\Omega\subset\mathbb R^3$ be nonempty, bounded and open with $C^1$ boundary and $T>0$. Work on $[0,T)$ in the smooth, invertible regime: $P(t,x)$ is smooth up to the boundary, each $P_t$ satisfies Cullen–Purser convexity with positive definite Hessian, and $A_t=\nabla P_t$ is a diffeomorphism onto $D_t=A_t(\Omega)$. Write $B_t=\nabla P_t^*$ for its inverse there, with $P_t^*(X)=\sup_{x\in\Omega}(x\cdot X-P_t(x))$. Assume the coordinate changes and their inverses are smooth in space and time up to the moving boundary.

Set $\nu_t\,dX=(A_t)_\#(\mathcal L^3|_\Omega)$ and $w_t(X)=J(X-B_t(X))$, where $J(a_1,a_2,a_3)=(-a_2,a_1,0)$. The inverse map transports $\nu_t\,dX$ optimally to $\mathcal L^3|_\Omega$ for squared Euclidean distance and is unique up to $\nu_t\,dX$-null sets. On $D_t$ the density has the classical expression

$$
\nu_t=\det D^2 P_t^*,\qquad B_t(D_t)=\Omega.
$$

The density vanishes off $D_t$ up to null sets. The dual velocity defined using $\nabla P_t^*$ almost everywhere on $\mathbb R^3$ is locally bounded and distributionally divergence-free.

A smooth velocity $u$ and $P$ satisfy the physical system with initial pressure $P(0,\cdot)$ if and only if the dual continuity equation holds on all of $\mathbb R^3$ with the pushed-forward initial data and

$$
u(t,x)=(\partial_t B_t)(A_t(x)) + D B_t(A_t(x))\,J(A_t(x)-x).
$$

Here $\partial_t B_t$ is taken at fixed dual position. The equivalence concerns smooth coordinate changes, not arbitrary weak solutions.

## Depends on

- [Physical semigeostrophic system](semigeostrophic-physical-system.md)
- [Dual system and its weak continuity equation](semigeostrophic-dual-system.md)
- [Monge transport maps and costs](../../../MeasureTheory/optimal-transport/geometric-and-dynamic-optimal-transport/monge-optimal-transport-problem.md)

## Proof depends on

- [Divergence theorem with boundary flux](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/divergence-theorem-on-a-bounded-domain-with-c1-boundary.md)
- [Brenier's theorem](../../../MeasureTheory/optimal-transport/brenier-s-theorem/brenier.md)
- [Monge–Ampère equation for the Brenier potential](../../../MeasureTheory/optimal-transport/geometric-and-dynamic-optimal-transport/monge-ampere-equation-for-brenier-potential.md)

## Sources

- J. C. O. Faria, M. C. Lopes Filho and H. J. Nussenzveig Lopes, [*Weak stability of Lagrangian solutions to the semigeostrophic equations*](https://arxiv.org/abs/0901.3890v1), Nonlinearity 22 (2009), 2521–2539, authors' version arXiv:0901.3890v1, §1, pp. 2–4, (3)–(4), the diffeomorphism and Monge–Ampère discussions and the velocity formula after (7). Invertibility is explicit here, not inferred from convexity alone.
- M. Feldman and A. Tudorascu, [*On Lagrangian solutions for the semi-geostrophic system with singular initial data*](https://people.math.wisc.edu/~mfeldman2/lpubl/semigeo-sing.pdf), SIAM J. Math. Anal. 45 (2013), 1616–1640, author's copy of 8 January 2013, §1, pp. 3–4, discussion preceding (9), (11)–(14), and §2, p. 6 after (21), for the inverse, optimal plan and forward equation.
- M. Cullen and M. Feldman, [*Lagrangian solutions of semigeostrophic equations in physical space*](https://people.math.wisc.edu/~mfeldman2/lpubl/cullen-feldman.pdf), SIAM J. Math. Anal. 37 (2006), 1371–1395, author's copy of 20 April 2005, §2.1, (2.3)–(2.8) and (2.12) with the formal reverse change immediately below it; §2.3, p. 9 around (2.44), for the velocity field.
