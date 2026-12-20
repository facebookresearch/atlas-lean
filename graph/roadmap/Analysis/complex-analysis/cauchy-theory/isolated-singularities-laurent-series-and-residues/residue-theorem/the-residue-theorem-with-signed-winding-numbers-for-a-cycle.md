# The residue theorem for a null-homologous cycle

Let $U\subseteq\mathbb C$ be open, $S\subseteq U$ finite and $f:U\setminus S\to\mathbb C$ holomorphic. The isolated singularities need not be poles.

Let $\Gamma=\sum_{j\in J}m_j\gamma_j$ be a cycle in $U\setminus S$. Here $J$ is finite, the weights $m_j$ are integers and the $\gamma_j$ are closed piecewise $C^1$ paths on compact intervals. Each piece has nonzero velocity, including the one-sided velocities at its endpoints. Integrals use the signed coefficients of the cycle:

$$
\int_\Gamma f(z)\,dz=\sum_{j\in J}m_j\int_{\gamma_j}f(z)\,dz.
$$

For $a$ off the trace write $n(\Gamma;a)=(2\pi i)^{-1}\int_\Gamma (z-a)^{-1}\,dz$. Suppose $\Gamma$ is null-homologous in $U$: this winding number vanishes for every $a\notin U$. The vanishing condition is imposed outside $U$, not at the points removed from $U$.

The residue formula attributed to Jiří Lebl, Theorem 5.3.2, p. 132 (not read; unverified), is

$$
\frac{1}{2\pi i}\int_\Gamma f(z)\,dz=\sum_{p\in S}n(\Gamma;p)\operatorname{Res}(f;p).
$$

A singularity with zero winding contributes nothing, while a negative winding changes the sign of its contribution. The sum is zero for $S=\varnothing$; for the empty cycle both sides are zero.

## Depends on

- [Topological space](../../../../../Topology/topological-spaces/topological-space.md): openness of $U$.
- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md): the function is holomorphic throughout the open set $U\setminus S$.
- [Finite set](../../../../../SetTheory/finite-sets/finite-set.md): the exception set is finite, not merely discrete in the domain.
- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): each representative path has coincident endpoints.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Complex integral along a piecewise smooth path](../../contour-integrals-and-antiderivatives/integral-on-a-piecewise-smooth-plane-path.md)
- [Cauchy-type integral of a continuous density](../../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): the constant density one gives the integral used in the index for each oriented path.
- [Winding number and null homology for a planar cycle](../argument-principle/weights-and-signed-winding/null-homologous-plane-cycle.md)
- [Residue of a function at a point](residue.md): the coefficient of the inverse first power in the Laurent series, equivalently a normalized small-circle integral.

## Proof depends on

- [The winding number of a planar cycle is an integer](integer-winding-of-a-planar-cycle.md)
- [Cauchy's theorem for cycles](../../the-general-cauchy-theorem-and-integral-formula/sum-curve-integral-eq-zero.md)
- [Piecewise continuous differentiability of a circle](../../winding-numbers-of-closed-piecewise-c1-paths/is-piecewise-c1-circle-path.md)
- [Trace of a circle](../../winding-numbers-of-closed-piecewise-c1-paths/range-circle-path-subset.md)
- [Winding number of a circle around an exterior point](../../winding-numbers-of-closed-piecewise-c1-paths/winding-number-circle-path-of-not-mem-cl.md)
- [Curve integral along a circle](../../winding-numbers-of-closed-piecewise-c1-paths/curve-integral-circle-path.md)
- [The residue as a circle integral](residue-eq-circle-integral.md)

## Related topics

- [Residue theorem for a curve winding once around its inside](two-pi-i-inv-mul-curve-integral-eq-finsu.md): the single-curve theorem with unit winding on the inside allows a relatively discrete exceptional set, but does not provide arbitrary signed winding coefficients.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=132), v1.10 (November 5, 2026), §5.3, Theorem 5.3.2, proof and Figure 5.1, printed p. 132, following Definition 5.3.1 on [p. 131](https://www.jirka.org/ca/ca.pdf#page=131) (not read; unverified). For paths, cycles, the index and null homology: Definitions 3.1.1 (p. 52), 3.2.5 (p. 61), 4.1.1 (p. 94) and 4.2.1 (p. 96); for Cauchy's theorem, Theorem 4.2.3 (p. 98) (not read; unverified).
- ATLAS, [winding number of a circle about an interior point](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/library/MathlibExt/Analysis/Complex/WindingNumber.lean#L570-L574).
