# Winding number and null homology for a planar cycle

A chain in an open set $U\subseteq\mathbb C$ is a finite integer combination of continuous paths in $U$ on compact intervals, each $C^1$ on finitely many closed pieces with nowhere-zero velocity on each piece (one-sided at its endpoints), with integrals taken by the same integer combination. Chains are equivalent if they have equal integrals against every continuous complex-valued function on $U$. A cycle is a chain equivalent to a sum of closed paths with integer coefficients. For a point $a$ off the trace of the cycle $\Gamma$ its index is

$$n(\Gamma;a)=\frac{1}{2\pi i}\int_\Gamma\frac{dz}{z-a}.$$

The cycle is homologous to zero **in $U$** when this index is zero for every $a\notin U$. This imposes no restriction to index zero or one for points in $U$ off the trace.

For a parametrized path $\gamma:[a,b]\to\mathbb C$ the underlying line integral is $\int_a^b f(\gamma(t))\gamma^{\prime}(t)\,dt$, summed piecewise when necessary (Lebl, Definition 3.1.3, p. 53).

## Depends on

- [Cauchy-type integral of a continuous density](../../../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md)
- [Path in a topological space](../../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Continuous differentiability on a set](../../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous map between topological spaces](../../../../../../Topology/topological-spaces/continuous-map.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §3.1.4, Definition 3.1.9, pp. 58–59; §3.2, Definition 3.2.5, p. 61; §§4.1–4.2, Definitions 4.1.1 and 4.2.1, pp. 94, 96. The regularity convention is Definition 3.1.1, pp. 52–53.
