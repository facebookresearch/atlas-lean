# The dual semigeostrophic system for densities

Let $\Omega\subset\mathbb R^3$ be nonempty, bounded and open, $\lambda_\Omega=\mathcal L^3|_\Omega$ and $T>0$. Take a nonnegative integrable initial density $\nu_0$ of mass $|\Omega|$. Write $\nu_t\,dX$ for the mass distribution at time $t$ in geostrophic coordinates. The unknowns are the nonnegative densities $\nu_t$ and convex modified pressures $P_t$ on $\Omega$.

The transport constraints and the dual potential are, for $0\le t<T$,

$$
(\nabla P_t)_\#\lambda_\Omega=\nu_t\,dX,\qquad
P_t^*(X)=\sup_{x\in\Omega}\{x\cdot X-P_t(x)\}.
$$

Here $F_\#\mu$ assigns a Borel set $A$ the mass $\mu(F^{-1}(A))$. In this density formulation the inverse transport is $(\nabla P_t^*)_\#(\nu_t\,dX)=\lambda_\Omega$. This is the transport formulation of the [second boundary value problem](semigeostrophic-second-boundary-problem.md) for the [Monge–Ampère equation](../../../MeasureTheory/optimal-transport/geometric-and-dynamic-optimal-transport/monge-ampere-equation-for-brenier-potential.md): the target is the volume measure on $\Omega$, not prescribed values of $P_t^*$ on a boundary.

The velocity and evolution equation are

$$
w_t(X)=J(X-\nabla P_t^*(X)),\qquad
\partial_t\nu+\nabla_X\cdot(\nu w)=0,\qquad J(a_1,a_2,a_3)=(-a_2,a_1,0).
$$

With $\nu$ and $\nu w$ locally integrable up to time zero, the weak equation with initial datum $\nu_0$ means that for every $\varphi\in C_c^1([0,T)\times\mathbb R^3)$,

$$
\int_0^T\!\int_{\mathbb R^3}
 (\partial_t\varphi+w_t\cdot\nabla_X\varphi)\nu_t\,dX\,dt
 +\int_{\mathbb R^3}\varphi(0,X)\nu_0(X)\,dX=0.
$$

## Depends on

- [Modified pressure and Cullen–Purser stability](semigeostrophic-physical-system.md)
- [Pushforward of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Fenchel conjugate](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md), with the pressure extended by $+\infty$ off $\Omega$
- [Distributional continuity equation](../../../MeasureTheory/optimal-transport/geometric-and-dynamic-optimal-transport/continuity-equation-weak-solutions.md)

## Proof depends on

None.

## Sources

- L. Ambrosio, M. Colombo, G. De Philippis and A. Figalli, [*A global existence result for the semigeostrophic equations in three dimensional convex domains*](https://arxiv.org/abs/1205.5435v2), Discrete Contin. Dyn. Syst. 34 (2014), 1251–1268, authors' version arXiv:1205.5435v2, (1.4) and Theorem 3.1, pp. 2 and 6, for both pushforwards in the convex, normalized setting.
- M. Cullen and M. Feldman, [*Lagrangian solutions of semigeostrophic equations in physical space*](https://people.math.wisc.edu/~mfeldman2/lpubl/cullen-feldman.pdf), SIAM J. Math. Anal. 37 (2006), 1371–1395, author's copy of 20 April 2005, (2.4)–(2.8), (2.16), (2.74)–(2.75) and Definition A.1.
- J. C. O. Faria, M. C. Lopes Filho and H. J. Nussenzveig Lopes, [*Weak stability of Lagrangian solutions to the semigeostrophic equations*](https://arxiv.org/abs/0901.3890v1), Nonlinearity 22 (2009), 2521–2539, authors' version arXiv:0901.3890v1, §1, p. 3, (4) and the following paragraph on the Monge–Ampère formulation.
