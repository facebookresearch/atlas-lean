# Which initial heat modes can one interior thermometer detect?

Let $L,\kappa>0$, let $f\in L^2(0,L;\mathbb R)$ be the initial temperature, and let $u$ be its Dirichlet heat evolution with diffusivity $\kappa$ and both endpoints held at zero. Fix $0<\alpha<1$. A thermometer gives the exact values $y_j=u(\alpha L,t_j)$ at any sequence of positive times $t_j\to\infty$. Write $e_n(x)=\sqrt{2/L}\sin(n\pi x/L)$, $f_n=\langle e_n,f\rangle$, $c=\kappa\pi^2/L^2$, and $b_n=e_n(\alpha L)f_n$ for $n\ge1$. Here $u$ is the separated series $u(x,t)=\sum_{n\ge1}f_ne_n(x)e^{-cn^2t}$ for $0\le x\le L$ and $t>0$.

The samples determine each $b_m$ successively by

$$
 b_m=\lim_{j\to\infty}e^{cm^2t_j}\left(y_j-\sum_{n=1}^{m-1} b_ne^{-cn^2t_j}\right).
$$

If $\alpha$ is irrational they determine $f$ uniquely. If $\alpha=p/q$ in lowest terms, the kernel of the observation map is exactly the closed span of $e_q,e_{2q},\ldots$: every other coefficient is recoverable. In either case, even on the closed span of the visible modes (the $e_n$ with $e_n(\alpha L)\ne0$), there is no constant bounding the input $L^2$ norm by the supremum of the temperature readings over all $t\ge t_0$, for any fixed delay $t_0>0$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md)
- [Single-mode solution of the Dirichlet heat equation](../../partial-differential-equations/parabolic-equations/heat-equation/single-mode-solution-of-the-dirichlet-heat-equation.md)

## Expansion

A good expansion links:

- a page stating the separated sine-series solution of the Dirichlet heat problem on an interval for initial data in $L^2$ (Ivrii, §6.1.1, (6.1.5)–(6.1.9));
- [Weierstrass M-test: normal convergence implies uniform convergence](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md), for the convergence of the series for $t>0$;
- a page stating that a Dirichlet series $\sum_n b_ne^{-cn^2t}$ with bounded coefficients determines its coefficients successively from its values along any sequence of times tending to infinity;
- a page stating that $\sin(m\pi p/q)=0$ exactly when $q$ divides $m$, for $p/q$ in lowest terms.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=219), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.1, (6.1.1)–(6.1.3), printed p. 209, for the Dirichlet heat problem, and (6.1.5)–(6.1.9), printed pp. 209–210, for the decaying modes and the initial sine coefficients. The main result is derived here.
