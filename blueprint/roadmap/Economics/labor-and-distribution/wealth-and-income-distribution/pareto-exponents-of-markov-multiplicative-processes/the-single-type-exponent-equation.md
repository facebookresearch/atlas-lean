
# The single-type exponent equation

In the [single-type process](the-single-type-process-is-a-geometric-product.md), with $\upsilon \in (0, 1)$ and $\psi(z) = \mathbb E[G^z]$:

1. the equation $\upsilon \psi(z) = 1$ has at most one positive and at most one negative solution;
2. if $\psi(z) < \infty$ for all $z > 0$ and $\mathbb P(G > 1) > 0$, it has exactly one positive solution $\alpha$, and, for $z \ge 0$, the stationary $S$ has $\mathbb E[S^z] < \infty$ exactly when $z < \alpha$.

## Depends on

- [The single-type process is a geometric product](the-single-type-process-is-a-geometric-product.md)

## Proof depends on

- [The single-type process is a geometric product](the-single-type-process-is-a-geometric-product.md): the moments of $S$.

*Item 1.* $\psi$ is convex on the interval where it is finite, since $z \mapsto G^z$ is convex, and $\upsilon\psi(0) = \upsilon < 1$. A convex function below $1$ at $0$ takes the value $1$ at most once on $(0, \infty)$: if $\upsilon\psi(z_1) = 1$ with $z_1 > 0$, then for $0 < z < z_1$ convexity gives $\upsilon\psi(z) < 1$, and for $z > z_1$ it gives $\upsilon\psi(z) > 1$. The same holds on $(-\infty, 0)$.

*Item 2.* $\psi$ is finite and convex on $[0, \infty)$, hence continuous on $(0, \infty)$; it is continuous at $0$ by dominated convergence, since $G^z \le 1 + G$ for $z \in [0, 1]$. With $\varepsilon > 0$ such that $\mathbb P(G > 1 + \varepsilon) > 0$,

$$\psi(z) \ge (1 + \varepsilon)^z\, \mathbb P(G > 1 + \varepsilon) \to \infty.$$

The intermediate value theorem then gives a positive root, unique by item 1. By the signs in item 1, for $z \ge 0$, $\upsilon\psi(z) < 1$ exactly when $z < \alpha$, and the moment formula of the single-type page gives the finiteness claim.

## Sources
- B. K. Beare and A. A. Toda, "Determination of Pareto exponents in economic models driven by Markov multiplicative processes", *Econometrica* 90(4):1811–1833, 2022, <https://doi.org/10.3982/ECTA17984> (version read: the typeset journal article): Section 4, Propositions 1 and 2 specialized to $N = 1$.
