# Holomorphic dependence after integration over a planar chain

Let $U\subseteq\mathbb C$ be open and $\Gamma$ a finite integer combination of continuous planar paths on compact real intervals, each $C^1$ on finitely many closed pieces with nonzero velocity there (one-sided at the ends of each piece). Let $K$ denote the union of their traces. Suppose $\psi:U\times K\to\mathbb C$ is jointly continuous and $\psi(\,\cdot\,,w)$ is holomorphic on $U$ at every fixed $w\in K$. Then

$$z\longmapsto\int_\Gamma\psi(z,w)\,dw$$

is holomorphic on $U$. Writing $\Gamma=\sum_j n_j\gamma_j$, with each path parametrized on $[a_j,b_j]$, its integral means $\sum_j n_j\int_{a_j}^{b_j}\psi(z,\gamma_j(t))\gamma_j^{\prime}(t)\,dt$ summed over the smooth pieces (Lebl, Definitions 3.1.3 and 3.1.9, pp. 53, 58). The chain is fixed independently of $z$; holomorphy in $w$ and closedness of the paths are not required.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Holomorphic dependence after integration over a real interval](holomorphic-dependence-of-a-unit-interval-integral.md): integrate $\psi(z,\gamma(t))\gamma'(t)$ on each closed smooth piece using its own continuous derivative up to the two endpoints, rescale its real interval, and sum with the chain coefficients.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §3.1.1, Definition 3.1.1, p. 52 (path regularity); §3.1.2, Definition 3.1.3, p. 53 (parametrized line integral), §3.1.4, Definition 3.1.9, pp. 58–59, and §3.4.1, Corollary 3.4.2 and its reduction to real intervals, p. 82.
