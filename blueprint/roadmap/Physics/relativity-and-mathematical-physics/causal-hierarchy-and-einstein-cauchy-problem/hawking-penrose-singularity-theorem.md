# Hawking–Penrose causal geodesic incompleteness theorem

Without assuming global hyperbolicity, a chronological spacetime obeying the timelike and null convergence conditions and the generic condition cannot be causally geodesically complete if it contains a trapped surface or trapped point.

Let $(M, g)$ be a connected smooth time-oriented Lorentzian manifold of dimension $n \ge 3$ and signature $(-, +, \dots, +)$. A spacetime satisfies the **generic condition** if every inextendible timelike or null geodesic $\gamma$ with tangent $V$ contains at least one point where the tidal curvature operator $X \mapsto R(X, V)V$ (restricted to $V^\perp$, or quotiented by $\operatorname{span}\{V\}$ in the null case) is nonzero: $V_{[a} R_{b]cd[e} V_{f]} V^c V^d \ne 0$.

**Theorem (Hawking–Penrose 1970).** No smooth spacetime $(M, g)$ of dimension $n \ge 3$ can be causally geodesically complete while simultaneously satisfying all four of the following conditions:

1. **Chronology:** $(M, g)$ contains no closed timelike curves.
2. **Convergence:** $\operatorname{Ric}(v, v) \ge 0$ for every causal (timelike or null) tangent vector $v$.
3. **Generic condition:** every inextendible causal geodesic satisfies the generic tidal curvature condition at some point.
4. **Trapping:** $(M, g)$ contains at least one of (i) a compact achronal subset without edge, (ii) a closed future- or past-trapped surface $S$, or (iii) a point $p$ whose future or past null cone begins to reconverge along every null generator.

Consequently, every spacetime satisfying (1)–(4) is causally geodesically incomplete: it contains at least one inextendible timelike or null geodesic of finite affine length. Unlike the 1965 Penrose theorem, no Cauchy hypersurface is assumed.

## Depends on

- [Lorentzian causal hierarchy of spacetimes](lorentzian-causal-hierarchy.md)
- [Timelike Raychaudhuri equation and focal-point bound](timelike-raychaudhuri-equation-and-conjugate-points.md)
- [Focusing of null geodesic congruences](../black-holes-and-singularities/null-congruence-focusing.md)
- [Closed trapped surfaces](../black-holes-and-singularities/is-closed-trapped-surface.md)
- [Null convergence condition](../lorentzian-geometry-and-causal-structure/null-convergence.md)

## Proof depends on

- [Penrose singularity theorem](../black-holes-and-singularities/penrose-singularity-theorem.md)
- [Hawking's cosmological singularity theorem](hawking-cosmological-singularity-theorem.md)

## Expansion

Break this umbrella theorem into: (1) conjugate points along complete causal geodesics from the convergence and generic conditions (Hawking–Ellis Prop. 4.4.2 and Prop. 4.4.5); (2) strong causality implied by chronology, generic condition, and null geodesic completeness (Hawking–Ellis Prop. 6.4.6); (3) future trapped sets $S$ whose horismos $E^+(S) = J^+(S) \setminus I^+(S)$ is compact, and the construction of a future-inextendible causal curve inside $D^+(E^+(S))$ when strong causality holds; and (4) construction of an inextendible achronal causal line without conjugate points, contradicting (1).

## Sources

- S. W. Hawking and R. Penrose, "The singularities of gravitational collapse and cosmology", *Proceedings of the Royal Society of London A* 314 (1970), 529–548. https://doi.org/10.1098/rspa.1970.0021, Theorem (Hawking–Penrose causal incompleteness theorem without global hyperbolicity).
- S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University Press, 1973. https://doi.org/10.1017/CBO9780511524646, Chapter 8, §8.2, Theorem 2 (complete proof of the Hawking–Penrose theorem).
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984. https://doi.org/10.7208/chicago/9780226870373.001.0001, Chapter 9, §9.5, Theorem 9.5.3 (Hawking–Penrose singularity theorem).
