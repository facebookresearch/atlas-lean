# Analytic continuation along homotopic curves

Let $U$ be a plane region. Let $\gamma_0$ and $\gamma_1$ be curves in $U$ from $a$ to $b$, joined by a homotopy in $U$ that fixes $a$ and $b$. Suppose $A$ is a function element in $U$ whose disc contains $a$, and that $A$ admits continuation along every curve in $U$ starting at $a$. If continuation along $\gamma_i$ gives $(g_i,D_i)$ for $i=0,1$, then $g_0$ and $g_1$ agree throughout $D_0\cap D_1$. The two terminal elements are direct continuations of each other.

## Depends on

- [Is Plane Domain](../../geometric-function-theory/univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md)
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Homotopy of plane curves with fixed endpoints](homotopy-of-plane-curves-with-fixed-endpoints.md)
- [Holomorphic function element](holomorphic-function-element.md)
- [Analytic continuation along a curve](analytic-continuation-along-a-curve.md)
- [Direct analytic continuation on overlapping discs](direct-analytic-continuation.md)

## Proof depends on

- [Uniqueness of analytic continuation along a fixed curve](uniqueness-along-a-fixed-curve.md)
- [The image of a compact subset under a map continuous on it](../../../../Topology/compactness/compact-subsets/image-of-compact-subset.md): the compact image of each closed parameter subinterval.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): compact parameter intervals and rectangles.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): the minimum distance from such an image to the complement of its disc.
- [The distance to a set is 1-Lipschitz](../../../../Topology/metric-spaces/distance-to-a-set.md)
- [The distance to a nonempty set vanishes exactly on its closure](../../../../Topology/metric-spaces/distance-to-a-set-vanishes-exactly-on-the-closure.md): positivity of that distance at each point of the image.
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): the finite cover of the homotopy parameter interval.
- [Identity theorem on open sets for one-dimensional complex manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-eq-on-of-is-open-2.md): identity on a nonempty open subset of the intersection of two discs.

## Expansion

Attach uniform continuity on the compact homotopy rectangle and the propagation of agreement through a finite chain of parameter neighborhoods in Theorem 4.9.10 (p. 43).

- Prove that if $H:[0,1]\times[0,1]\to U$ is a homotopy of $\gamma_0$ and $\gamma_1$ in $U$ fixing $a$ and $b$, $\gamma_s=H(\cdot,s)$, and $(h_1,E_1),\dots,(h_n,E_n)$ is a continuation of $A$ along $\gamma_s$ with a partition $0=t_0<\dots<t_n=1$ and $\gamma_s([t_{i-1},t_i])\subseteq E_i$, then there is $\delta>0$ such that the same chain is a continuation of $A$ along $\gamma_{s_1}$ whenever $|s-s_1|<\delta$ (Ash and Novinger, 2004, §4.9, proof of Theorem 4.9.10, p. 43).
- Prove that if, for each $s\in[0,1]$, the terminal elements $(g_s,D_s)$, whose discs all contain the common endpoint $b$ of the curves, satisfy $g_s=g_{s_1}$ on $D_s\cap D_{s_1}$ for all $s_1$ in an open interval about $s$, then $g_0=g_1$ on $D_0\cap D_1$ (stated without proof in Ash and Novinger, 2004, §4.9, proof of Theorem 4.9.10, p. 43).

## Sources

- Robert B. Ash and W. P. Novinger, *Complex Variables*, second edition (authors’ 2004 electronic text), chapter 4, §4.9, Theorem 4.9.10, pp. 42–43; endpoint convention in Definition 4.9.9, p. 42. [Original chapter on Robert Ash’s faculty site](https://faculty.math.illinois.edu/~r-ash/CV/CV4.pdf); [copy read: Internet Archive capture of 3 October 2022](https://web.archive.org/web/20221003075635id_/https://faculty.math.illinois.edu/~r-ash/CV/CV4.pdf).
