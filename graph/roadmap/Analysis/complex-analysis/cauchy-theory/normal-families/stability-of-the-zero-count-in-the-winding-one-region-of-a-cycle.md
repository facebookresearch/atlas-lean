# Stability of the zero count in the winding-one region of a cycle

Let $U\subseteq\mathbb C$ be open. Let $f_n,f:U\to\mathbb C$ be holomorphic, with $f_n\to f$ uniformly on every compact subset of $U$. Consider a plane cycle $\Gamma$ in $U$, represented by a finite integer sum of oriented closed piecewise $C^1$ paths, regular on their smooth pieces. Write $T$ for the union of their traces and, for $a\notin T$, put

$$n(\Gamma;a)=\frac{1}{2\pi i}\int_\Gamma\frac{d\zeta}{\zeta-a},$$

using the same integer coefficients in the integral. Assume $n(\Gamma;a)=0$ outside $U$, and $n(\Gamma;a)\in\{0,1\}$ everywhere off $T$. If $f$ has no zeros on $T$ and has $k$ zeros, counted with multiplicity, in

$$V=\{a\in U\setminus T : n(\Gamma;a)=1\},$$

then every sufficiently large $n$ has the same count $k$ for $f_n$ in $V$. This is a count on the winding-one region, not on the interiors of the component paths counted separately. A zero of $f$ on the trace can invalidate the conclusion: on the unit circle the limit $z-1$ has a boundary zero, while the approximants $z-(1-1/n)$ have a zero inside the disc and $z-(1+1/n)$ do not.

## Depends on

- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md): the functions $f_n$ and $f$ are holomorphic on the open set $U$.
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): each closed path has equal initial and final points; no simplicity of its trace is required.
- [Cauchy-type integral of a continuous density](../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): density one gives the reciprocal kernel integral off each oriented trace.
- [Multiplicity of a root of $f = w$](../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md): add the orders of the zeros in the indicated open set; two zeros that coalesce may contribute a double zero.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): the sequence converges uniformly on each compact subset of the open domain.

## Proof depends on

- [The image of a compact subset under a map continuous on it](../../../../Topology/compactness/compact-subsets/image-of-compact-subset.md): each trace is the continuous image of a compact interval, so their finite union is compact in $U$. For the empty family the winding number is identically zero and both counts in the empty region are zero.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): on the nonempty trace $|f|$ has a positive minimum $\delta$. Uniform convergence on this one compact set gives $|f_n-f|<\delta$ throughout $T$ for every sufficiently large $n$.
- [First derivative of a Cauchy-type integral](../winding-numbers-of-closed-piecewise-c1-paths/first-derivative-of-a-cauchy-type-integral.md): each reciprocal-kernel integral is differentiable, hence continuous, off its trace. There the summed index can only be zero or one, so is locally constant. As it is zero outside $U$, the set $V$ is the entire index-one locus off $T$, is open, and has $\partial V\subseteq T$. In particular $\overline V\subseteq V\cup T\subseteq U$.
- [Winding numbers vanish near infinity](../winding-numbers-of-closed-piecewise-c1-paths/eventually-winding-number-eq-zero.md): every path index vanishes sufficiently far away and there are only finitely many paths. The set $V$ is therefore bounded, even if $U$ is unbounded.
- [Holomorphic maps of several complex variables are analytic](../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md): in one dimension this gives analyticity on a neighborhood of each point of $\overline V$ for both $f$ and $f_n$.
- [Rouché's theorem for bounded open sets](../isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-of-is-bounded.md): apply the bounded-open-set comparison on $V$. Its frontier is contained in $T$, where $|f_n-f|<\delta\le |f|$. Thus the two counts in $V$ agree, with multiplicities; the same index threshold works for the whole region.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=142), v1.10 (November 5, 2026), §5.4.3, Theorem 5.4.6, proof and boundary-zero example, printed p. 142; cycle and index conventions in Definitions 3.2.5 and 4.1.1, pp. 61 and 94. Lebl uses Rouché’s theorem for the cycle; the bounded-open-set form applies to the same winding-one region.
