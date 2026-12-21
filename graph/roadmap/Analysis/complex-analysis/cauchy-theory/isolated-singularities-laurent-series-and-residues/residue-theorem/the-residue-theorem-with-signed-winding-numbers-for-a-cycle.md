# The residue theorem with signed winding numbers for a cycle

Let $U\subseteq\mathbb C$ be open, let $S\subset U$ be finite, and let $f:U\setminus S\to\mathbb C$ be holomorphic. Let $\Gamma$ be a cycle in $U\setminus S$, represented by a finite integer combination of closed piecewise $C^1$ paths regular on each piece, including at its one-sided endpoints. Integrals over $\Gamma$ use the signed coefficients of that combination. Write $n(\Gamma;a)=(2\pi i)^{-1}\int_\Gamma (z-a)^{-1}\,dz$ for its winding number about a point off the trace.

Suppose $\Gamma$ is null-homologous in $U$, meaning that $n(\Gamma;a)=0$ for all $a\notin U$. Then

$$\frac{1}{2\pi i}\int_\Gamma f(z)\,dz=\sum_{p\in S}n(\Gamma;p)\operatorname{Res}(f;p).$$

The vanishing condition is imposed outside $U$, not at the points removed from $U$. A singularity with zero winding contributes nothing, while a negative winding changes the sign of its contribution. The isolated singularities need not be poles.

## Depends on

- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md): the function is holomorphic throughout the open set $U\setminus S$.
- [Finite set](../../../../../SetTheory/finite-sets/finite-set.md): the exception set is finite, not merely discrete in the domain.
- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): each representative path has coincident endpoints.
- [Cauchy-type integral of a continuous density](../../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): the constant density one gives the integral used in the index for each oriented path.
- [Residue of a function at a point](residue.md): the residue is the coefficient of the inverse first power in the Laurent series, equivalently a normalized circle integral.

## Proof depends on

- [Is Piecewise C1 circle Path](../../winding-numbers-of-closed-piecewise-c1-paths/is-piecewise-c1-circle-path.md): choose disjoint closed discs in $U$ around the finitely many points of $S$, with no other point of $S$ in each disc. Subtract the positive boundary circle about $p$ from $\Gamma$ with signed multiplicity $n(\Gamma;p)$.
- [Winding number of a circle around an exterior point](../../winding-numbers-of-closed-piecewise-c1-paths/winding-number-circle-path-of-not-mem-cl.md): each subtracted circle has index zero at every point outside $U$ and at every other point of $S$. Its index about its own center is one: for $z=p+re^{it}$ the normalized integral of $(z-p)^{-1}\,dz$ is $(2\pi i)^{-1}\int_0^{2\pi}i\,dt=1$. Thus the difference cycle is null-homologous in $U\setminus S$.
- [The residue as a circle integral](residue-eq-circle-integral.md): apply Cauchy’s null-cycle theorem to the difference; replacing each normalized small-circle integral by the residue gives the formula.

## Expansion

Attach integrality of the winding number of a cycle off its trace (Proposition 4.1.2, pp. 94–95), so the small-circle multiplicities are integers, and Cauchy’s theorem for a null-homologous cycle in the punctured open set (Theorem 4.2.3, p. 98).

## Related topics

- [Residue theorem for a curve winding once around its inside](two-pi-i-inv-mul-curve-integral-eq-finsu.md): the single-curve theorem with unit winding on the inside allows a relatively discrete exceptional set, but does not provide arbitrary signed winding coefficients.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=132), v1.10 (November 5, 2026), §5.3, Theorem 5.3.2, proof and Figure 5.1, printed p. 132, following Definition 5.3.1 on [p. 131](https://www.jirka.org/ca/ca.pdf#page=131). For the cycle, index and null-homology conventions see Definition 3.1.1 (p. 52), Definition 3.2.5 (p. 61), Definition 4.1.1 (p. 94), and Definition 4.2.1 (p. 96).
