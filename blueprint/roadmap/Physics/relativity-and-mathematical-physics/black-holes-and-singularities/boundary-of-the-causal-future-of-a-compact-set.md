# Boundary of the causal future of a compact set

**Theorem.** In a globally hyperbolic spacetime, the boundary of the causal future of a compact set $S$ is $J^{+}(S) \setminus I^{+}(S)$ and, when nonempty, is a closed achronal topological hypersurface. When $S$ is a compact spacelike submanifold of codimension two, every point of this boundary that is not on $S$ is reached from $S$ by a future-directed causal curve, and every such curve is a null geodesic that lies in the boundary, leaves $S$ orthogonally and meets no focal point of $S$ before its endpoint.

Setting. $(M, g, T)$ is a [globally hyperbolic](../lorentzian-geometry-and-causal-structure/global-hyperbolicity.md) [spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md) of dimension $n$, with $I^{+}$ and $J^{+}$ as on [causal curves and causal futures](../lorentzian-geometry-and-causal-structure/causal-curves-and-causal-futures.md) and [achronal sets](../lorentzian-geometry-and-causal-structure/achronal-sets.md) as defined there. A topological hypersurface is a subset that is a topological submanifold of $M$ of dimension $n - 1$ without boundary (a $C^0$ hypersurface). Let $S \subseteq M$ be compact.

1. $J^{+}(S)$ is closed in $M$, and

    $$
    \partial J^{+}(S) = \partial I^{+}(S) = J^{+}(S) \setminus I^{+}(S).
    $$

2. If $\partial J^{+}(S)$ is nonempty, it is a closed achronal topological hypersurface of $M$.

3. Let $S$ moreover be a smooth spacelike submanifold of dimension $n - 2$, and let $p \in \partial J^{+}(S) \setminus S$. Then some future-directed causal curve runs from $S$ to $p$. Every such curve, suitably reparametrized, is a null geodesic $\gamma$ from a point $q \in S$ to $p$ such that $\gamma$ lies in $\partial J^{+}(S)$, $\gamma'(0)$ is orthogonal to $T_q S$, and no point of $\gamma$ strictly between $q$ and $p$ is a [focal point](focal-points-of-a-spacelike-submanifold-of-codimension-two.md) of $S$ along $\gamma$.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Causal curves and causal futures](../lorentzian-geometry-and-causal-structure/causal-curves-and-causal-futures.md)
- [Achronal sets](../lorentzian-geometry-and-causal-structure/achronal-sets.md)
- [Global hyperbolicity](../lorentzian-geometry-and-causal-structure/global-hyperbolicity.md)
- [Focal points of a spacelike submanifold of codimension two](focal-points-of-a-spacelike-submanifold-of-codimension-two.md)

## Proof depends on

None.

## Expansion

This node is to be broken down: its proof uses the following results, which a good expansion states on pages of their own. Part 1: $J^{\pm}$ of a compact set is closed in a globally hyperbolic spacetime (Galloway, Proposition 4.3, by a limit-curve argument), and for every set $A$ the interior of $J^{+}(A)$ is $I^{+}(A)$ and $J^{+}(A)$ lies in the closure of $I^{+}(A)$ (Galloway, Proposition 2.3), which give the displayed equalities (Galloway, eq. (7.24)). Part 2: a nonempty achronal boundary $\partial I^{+}(A)$ is a closed achronal $C^0$ hypersurface (Galloway, Proposition 3.1; Witten, Sections 5.2–5.3). Part 3: if a future-directed causal curve from $S$ to a point $p$ is not, after reparametrization, a null geodesic, or leaves $S$ non-orthogonally, or passes a focal point of $S$ before $p$, then $p \in I^{+}(S)$; and when $p \notin I^{+}(S)$, no point of a causal curve from $S$ to $p$ is in $I^{+}(S)$ (Galloway, Proposition 2.1 and the proof of Theorem 7.1; Witten, Section 5.2, where the curves of part 3 are the prompt ones).

This page supplies the structure of $\partial J^{+}(S)$ used in the [Penrose singularity theorem](penrose-singularity-theorem.md) and in [compactness of the boundary of the future under focusing](compactness-of-the-boundary-of-the-future-under-focusing.md). Continued beyond its first focal point, a null geodesic orthogonal to $S$ is no longer prompt, so its later points lie in $I^{+}(S)$ and off the boundary (Witten, Section 5.6).

## Sources

- G. J. Galloway, "Notes on Lorentzian causality", lecture notes, ESI-EMS-IAMP Summer School on Mathematical Relativity, Vienna, 2014: Definition 4.1 (global hyperbolicity), Propositions 2.1, 2.3, 3.1 and 4.3, and the proof of Theorem 7.1, eq. (7.24) and the orthogonality and focal-point steps after it. Spacetimes there are connected and time-oriented. https://www.math.miami.edu/~galloway/vienna-course-notes.pdf
- E. Witten, "Light rays, singularities, and all that", Reviews of Modern Physics 92 (2020), 045004; arXiv:1901.03928v6, Section 5.2 (promptness and focal points; $J^{+}(W)$ and $\partial J^{+}(W)$ closed for compact $W$ in a globally hyperbolic spacetime; every causal curve from $W$ to a point of $\partial J^{+}(W)$ is prompt, hence an orthogonal null geodesic without focal points; $\partial J^{+}(W)$ is achronal) and Section 5.3 ($\partial J^{+}(W)$ is a codimension-one topological submanifold). https://doi.org/10.1103/RevModPhys.92.045004
