# Penrose singularity theorem

**Theorem (Penrose 1965).** A connected spacetime with a non-compact Cauchy hypersurface that satisfies the null convergence condition and contains a closed trapped surface is future null geodesically incomplete.

Precise statement. Let $(M, g)$ be a smooth, connected, time-oriented Lorentzian manifold of dimension $n \ge 3$ such that:

1. $M$ has a non-compact Cauchy hypersurface (so $M$ is globally hyperbolic);
2. $R_{ab} k^a k^b \ge 0$ for every null vector $k$ (the null convergence condition; under the Einstein equations it is equivalent to the null energy condition $T_{ab} k^a k^b \ge 0$);
3. $M$ contains a closed trapped surface: a nonempty compact embedded spacelike submanifold $S$ of codimension two, without boundary, such that the null expansion $\theta_k(q)$ is negative for every $q \in S$ and every future-directed null vector $k$ normal to $S$ at $q$; locally, both future-directed null expansions $\theta_{+}$ and $\theta_{-}$ are negative.

Then some future-directed null geodesic of $M$ is incomplete: it cannot be extended to all values of an affine parameter. More precisely, fix affine parameters on the future-directed null geodesics orthogonal to $S$, vanishing on $S$ and normalized smoothly along $S$: for instance $\lambda \mapsto \exp_q(\lambda k)$ for $k$ in the normalized future null normal bundle $N^{+}S$ (the future-directed null normals with $-g(k, T) = 1$ for a time orientation $T$, a compact two-sheeted covering of $S$, which needs no global choice of the two null normal directions). Define the null expansions $\theta_k$ with these null normals. Since $N^{+}S$ is compact, $\theta_k < -w$ on $N^{+}S$ for some constant $w > 0$, and some future-directed null geodesic orthogonal to $S$ cannot be extended beyond affine parameter $(n-2)/w$.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Geodesics and future null geodesic completeness](../lorentzian-geometry-and-causal-structure/geodesics-and-future-null-geodesic-completeness.md)
- [Cauchy hypersurfaces](../lorentzian-geometry-and-causal-structure/cauchy-hypersurfaces.md)
- [Null convergence condition](../lorentzian-geometry-and-causal-structure/null-convergence-condition.md)
- [Closed trapped surface](closed-trapped-surface.md)

## Proof depends on

- [Focusing of null geodesic congruences](null-congruence-focusing.md)
- [Boundary of the causal future of a compact set](boundary-of-the-causal-future-of-a-compact-set.md)
- [Compactness of the boundary of the future under focusing](compactness-of-the-boundary-of-the-future-under-focusing.md)
- [No compact achronal hypersurface with a non-compact Cauchy hypersurface](no-compact-achronal-hypersurface-with-a-non-compact-cauchy-hypersurface.md)

## Expansion

This node is to be broken down. The proof runs as follows. Suppose every future-directed null geodesic orthogonal to $S$ extends to affine parameter $a = (n-2)/w$. By [focusing](null-congruence-focusing.md), each has a focal point of $S$ by then, so the boundary $\partial J^{+}(S)$ is compact by [compactness of the boundary of the future under focusing](compactness-of-the-boundary-of-the-future-under-focusing.md). By [the boundary of the causal future of a compact set](boundary-of-the-causal-future-of-a-compact-set.md), $\partial J^{+}(S) = J^{+}(S) \setminus I^{+}(S)$, and it is a closed achronal topological hypersurface once it is nonempty. It is nonempty since $S$ is: otherwise $S \subseteq I^{+}(S)$, so by compactness $S$ lies in $I^{+}(q_1) \cup \dots \cup I^{+}(q_m)$ for some $q_i \in S$, each $q_i$ lies in some $I^{+}(q_j)$, and following these relations around a cycle gives a closed timelike curve, which a globally hyperbolic spacetime does not have. A nonempty compact achronal topological hypersurface contradicts [the absence of compact achronal hypersurfaces](no-compact-achronal-hypersurface-with-a-non-compact-cauchy-hypersurface.md).

The pages for the steps above list what their own proofs still need. Incompleteness does not say that curvature blows up; Hawking and Penrose later replaced the Cauchy-hypersurface assumption by causality and energy conditions, and the trapped surface is the input that gravitational collapse supplies.

## Sources

- R. Penrose, "Gravitational collapse and space-time singularities", Physical Review Letters 14 (1965), 57–59. https://doi.org/10.1103/PhysRevLett.14.57
- J. M. M. Senovilla and D. Garfinkle, "The 1965 Penrose singularity theorem", Classical and Quantum Gravity 32 (2015), 124008; arXiv:1410.5226v2, Section 4, Theorem 2 (stated with the null convergence condition, eq. (6) for null vectors, of Section 3). https://doi.org/10.1088/0264-9381/32/12/124008
- S. W. Hawking and R. Penrose, "The singularities of gravitational collapse and cosmology", Proceedings of the Royal Society of London A 314 (1970), 529–548. https://doi.org/10.1098/rspa.1970.0021
- G. J. Galloway, "Notes on Lorentzian causality", lecture notes, ESI-EMS-IAMP Summer School on Mathematical Relativity, Vienna, 2014, Section 7, Theorem 7.1 and its proof (the theorem for globally hyperbolic spacetimes with non-compact Cauchy surfaces under the null energy condition, stated as $\operatorname{Ric}(X, X) \ge 0$ for null $X$). https://www.math.miami.edu/~galloway/vienna-course-notes.pdf
- E. Witten, "Light rays, singularities, and all that", Reviews of Modern Physics 92 (2020), 045004; arXiv:1901.03928v6, Sections 5.4–5.6 (focusing, trapped surfaces, and in Section 5.6 the theorem with its quantitative form: if the null expansions satisfy $\dot A/A < -w$, some orthogonal null geodesic cannot be extended beyond affine parameter $(D-2)/w$). Witten states the theorem with the null energy condition and the Einstein equations, and his proof uses them only through $R_{uu} \ge 0$; under the null convergence condition his eq. (5.11) gives the same focusing inequality directly. https://doi.org/10.1103/RevModPhys.92.045004
