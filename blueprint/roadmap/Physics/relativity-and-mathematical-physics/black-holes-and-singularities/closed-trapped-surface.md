# Closed trapped surface

**Definition.** A closed trapped surface in a spacetime is a compact spacelike submanifold of codimension two, without boundary, whose two future null expansions are negative everywhere.

Let $(M, g, T)$ be a [spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md) of dimension $n \ge 3$ with [Levi-Civita connection](../lorentzian-geometry-and-causal-structure/levi-civita-connection-of-a-lorentzian-metric.md) $\nabla$, and let $S \subseteq M$ be a nonempty compact embedded smooth submanifold of dimension $n - 2$ without boundary that is spacelike: $g$ restricted to each $T_q S$ is positive definite.

1. Each normal space $(T_q S)^{\perp}$ is a timelike plane and contains exactly two future-directed null directions. When the normal bundle of $S$ is trivial, $S$ has smooth future-directed null normal vector fields $k_{+}$ and $k_{-}$ spanning these two directions at every point, unique up to multiplication by positive smooth functions.
2. For a smooth future-directed null normal field $k$ on an open subset of $S$, the null second fundamental form is $\chi_k(X, Y) = g(\nabla_X k, Y)$ for $X, Y \in T_q S$; it is symmetric, and at $q$ it depends only on $k(q)$. The null expansion is its trace in the induced metric of $S$, $\theta_k = \operatorname{tr}_S \chi_k = \operatorname{div}_S k$, so $\theta_k(q)$ is defined for every future-directed null normal vector $k \in (T_q S)^{\perp}$; write $\theta_{\pm} = \theta_{k_{\pm}}$.
3. $S$ is a closed trapped surface if $\theta_k(q) < 0$ for every $q \in S$ and every future-directed null vector $k$ normal to $S$ at $q$; with fields $k_{\pm}$ as in 1, if $\theta_{+} < 0$ and $\theta_{-} < 0$ everywhere on $S$.

Replacing $k$ by $f k$ with $f > 0$ multiplies $\theta_k$ by $f$, so the condition depends only on the two null normal directions at each point.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Levi-Civita connection of a Lorentzian metric](../lorentzian-geometry-and-causal-structure/levi-civita-connection-of-a-lorentzian-metric.md)

## Proof depends on

None.

## Sources

- G. J. Galloway, "Notes on Lorentzian causality", lecture notes, ESI-EMS-IAMP Summer School on Mathematical Relativity, Vienna, 2014, Section 7 (closed spacelike submanifolds of codimension two, their two future null normal directions, null normal fields $l_{\pm}$ when the normal bundle is trivial, the null second fundamental forms $\chi_{\pm}$, eq. (7.5), the null expansions $\theta_{\pm} = \operatorname{tr} \chi_{\pm} = \operatorname{div}_\Sigma l_{\pm}$, eq. (7.6), and trapped surfaces, $\theta_{+} < 0$ and $\theta_{-} < 0$), and Section 6 (the null Weingarten map at a point is determined by the value of the null field there; rescaling by $f > 0$ multiplies the expansion by $f$). https://www.math.miami.edu/~galloway/vienna-course-notes.pdf
- E. Witten, "Light rays, singularities, and all that", Reviews of Modern Physics 92 (2020), 045004; arXiv:1901.03928v6, Section 5.5 (a trapped surface is a codimension-two spacelike submanifold on which the expansion of each family of orthogonal future-going null geodesics is everywhere negative). https://doi.org/10.1103/RevModPhys.92.045004
- R. Penrose, "Gravitational collapse and space-time singularities", Physical Review Letters 14 (1965), 57–59. https://doi.org/10.1103/PhysRevLett.14.57
