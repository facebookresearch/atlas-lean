# Only finitely many zeros and poles have nonzero cycle index

Let $U\subseteq\mathbb C$ be open and let $\Gamma$ be a cycle in $U$ represented by a finite integer combination of closed piecewise $C^1$ paths, regular on each piece including at its one-sided endpoints. Write $T$ for the trace of these paths. The index off $T$ is the signed sum of their winding numbers, that is, $n(\Gamma;z)=(2\pi i)^{-1}\int_\Gamma(\zeta-z)^{-1}\,d\zeta$. Suppose it vanishes for every $z\notin U$, so the cycle is null-homologous in $U$.

Let $f$ be meromorphic on $U$, with neither a zero nor a pole on $T$. Only finitely many of its zeros and poles have nonzero index. There is an open set $U'\subseteq U$ containing $T$ such that $\Gamma$ remains null-homologous in $U'$ and every zero or pole of $f$ in $U'$ has nonzero index. Thus restricting to $U'$ retains exactly the zeros and poles that contribute to the argument principle.

## Depends on

- [Winding number and null homology for a planar cycle](weights-and-signed-winding/null-homologous-plane-cycle.md)
- [Cauchy-type integral of a continuous density](../../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): the index uses density one and the usual normalization on each path.
- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the closed path representatives have image in the open set.
- [Meromorphic function on a region](../isolated-singularities/meromorphic-function-on-a-region.md): meromorphy on $U$ means meromorphy in that sense on each component of $U$, with poles as on the linked isolated-singularity page.
- [Finite set](../../../../../SetTheory/finite-sets/finite-set.md): finiteness concerns the contributing points, not all zeros and poles in the open set.

## Proof depends on

- [First derivative of a Cauchy-type integral](../../winding-numbers-of-closed-piecewise-c1-paths/first-derivative-of-a-cauchy-type-integral.md): off $T$, differentiating the index gives the integral of $(\zeta-z)^{-2}$ with the same normalization.
- [Fundamental theorem of contour integration](../../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): this integrand has primitive $-1/(\zeta-z)$ along the closed paths, so that derivative is zero.
- [A function with zero derivative on a region is constant](../../cauchy-riemann-equations/zero-derivative-on-region-is-constant.md): the index is locally constant off $T$. Hence the union $K$ of $T$ and the nonzero-index set is closed, since its complement is open. Null homology gives $K\subset U$.
- [Winding numbers vanish near infinity](../../winding-numbers-of-closed-piecewise-c1-paths/eventually-winding-number-eq-zero.md): $K$ is bounded: apply vanishing near infinity to the finite family of paths, whose traces are compact. In particular $K$ is compact in the plane. Any component of $U$ missing $T$ has constant index zero: if it is a proper component, use a boundary point outside $U$, where the index is locally zero; if it is the whole plane the cycle has empty trace.
- [A holomorphic function not identically zero has finitely many zeros in a disc](../finite-zeros-in-ball-of-not-identically.md): on a component meeting $T$ the function is not identically zero. Indeed, within that component the set of points where $f$ vanishes on a neighborhood is open and closed: it cannot accumulate at a pole, and at any other limit point the finite-zero disc theorem forces $f$ to vanish on a disc. This set misses the trace and is therefore empty. Its zeros and poles are locally finite there: near a pole its modulus tends to infinity, and off the poles the isolated-zero theorem applies. A component on which $f$ vanishes identically need not have isolated zeros, but it is disjoint from $K$.
- [Compactness by finite subcovers](../../../../../Topology/compactness/compact-subsets/finite-subcover.md): cover $K$ by finitely many open discs in the components meeting $T$, each containing at most finitely many zeros and poles. Their union contains every point of nonzero index; delete from that union the finitely many zeros and poles of index zero. The resulting open set still contains $K$, so all points outside it have index zero.

## Related topics

- [Argument principle for a simple closed curve](argument-principle.md): the simple-curve formula counts on its inside, whereas the reduction here uses the nonzero-index set of an arbitrary cycle.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=136), v1.10 (November 5, 2026), §5.4, discussion of Theorem 5.4.1 across pp. 136–137. The prose states that only finitely many zeros and poles have nonzero index; its proof is posed as an exercise in [Exercise 5.4.1, p. 138](https://www.jirka.org/ca/ca.pdf#page=138). It also states that one may shrink the open set, preserving null homology, until only finitely many zeros and poles remain. The precise restriction in which every remaining zero or pole has nonzero index is posed as an exercise in Exercise 5.4.2 on the same page. Local constancy and vanishing on the unbounded component are Proposition 4.1.3, pp. 95–96.
