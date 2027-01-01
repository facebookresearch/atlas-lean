# The volume-preserving flow in geostrophic coordinates

Take $\Omega,P_0,p,T$ as in [dual existence from an initial pressure](semigeostrophic-pressure-existence.md). For the solution $(\nu,P)$ obtained there by [time discretization](semigeostrophic-time-steps.md), set $w_t(X)=J(X-\nabla P_t^*(X))$, where $J(a_1,a_2,a_3)=(-a_2,a_1,0)$.

Choose $R$ sufficiently large in terms of $\Omega,T$ and $\|\nabla P_0\|_{L^\infty(\Omega)}$, so $B(0,R)$ contains the supports of the densities. For a smooth $\zeta:\mathbb R\to[0,1]$ equal to one on $[-R,R]$ and zero outside $(-R-1,R+1)$, put

$$
H_i(X)=\zeta(|X_i|)X_i\quad (i=1,2,3),\qquad
V_t(X)=J(H(X)-\nabla P_t^*(X)).
$$

The field $V$ is bounded, agrees almost everywhere with $w$ inside the ball, is distributionally divergence-free in space, and has bounded spatial variation on each bounded ball uniformly in time. There is a locally bounded Borel flow $\Phi:[0,T)\times\mathbb R^3\to\mathbb R^3$ with these properties:

- For almost every $X$ the path starts at $X$, is Lipschitz and satisfies $\partial_t\Phi_t(X)=V_t(\Phi_t(X))$ almost everywhere. For $\nu_0\,dX$-almost every starting point the same equation holds with $w$ in place of $V$.
- Every $\Phi_t$ preserves Lebesgue measure and has a measure-preserving inverse $\Psi_t$ modulo null sets, with $\Psi$ jointly Borel and $\Psi_0=\mathrm{id}$.
- At every $0\le t<T$,

    $$
    \nu_t\,dX=(\Phi_t)_\#(\nu_0\,dX),\qquad
    \nu_t=\nu_0\circ\Psi_t\quad\text{almost everywhere}.
    $$

## Depends on

- [Dual system and velocity](semigeostrophic-dual-system.md)
- [Bounded variation](../../../Analysis/function-spaces/variational-and-total-variation-regularization/multidimensional-total-variation-and-bv-space.md) on balls, component by component
- [Dual existence from an initial modified pressure](semigeostrophic-pressure-existence.md)
- [Compactness of the semigeostrophic time steps](semigeostrophic-time-steps.md)

## Proof depends on

- [Transport by a bounded volume-preserving flow](transport-by-volume-preserving-flow.md)
- [Grönwall's integral inequality](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

The regular-flow input to separate out is existence, almost-everywhere invertibility and stability under smooth approximation for divergence-free fields of locally bounded variation.

## Sources

- M. Cullen and M. Feldman, [*Lagrangian solutions of semigeostrophic equations in physical space*](https://people.math.wisc.edu/~mfeldman2/lpubl/cullen-feldman.pdf), SIAM J. Math. Anal. 37 (2006), 1371–1395, author's copy of 20 April 2005, §2.3, (2.44)–(2.49), Lemmas 2.8 and 2.9, and Proposition 2.11, (2.60)–(2.61). The representation is for the constructed solution, not a uniqueness statement for the coupled system.
