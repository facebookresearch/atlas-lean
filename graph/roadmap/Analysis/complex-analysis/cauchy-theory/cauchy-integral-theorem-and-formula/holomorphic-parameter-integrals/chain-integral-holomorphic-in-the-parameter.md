# Holomorphic dependence after integration over a planar chain

Let $U\subseteq\mathbb C$ be open and $\Gamma$ a finite integer combination of piecewise $C^1$ paths in the plane. Let $K$ denote the union of their traces. Suppose $\psi:U\times K\to\mathbb C$ is jointly continuous and $\psi(\,\cdot\,,w)$ is holomorphic on $U$ at every fixed $w\in K$. Then

$$z\longmapsto\int_\Gamma\psi(z,w)\,dw$$

is holomorphic on $U$. The chain is fixed independently of $z$; holomorphy in $w$ and closedness of the paths are not required.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [Holomorphic dependence after integration over a real interval](interval-integral-holomorphic-in-the-parameter.md): on each smooth piece, use the joint integrand $\psi(z,\gamma(t))\gamma'(t)$ after rescaling the real parameter interval; then add the finitely many integrals with their integer coefficients.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §3.1.2, p. 53 (parametrized line integral), §3.1.4, Definition 3.1.9, pp. 58–59, and §3.4.1, Corollary 3.4.2 and its reduction to real intervals, p. 82.
