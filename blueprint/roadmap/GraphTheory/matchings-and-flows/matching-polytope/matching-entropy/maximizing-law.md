# An entropy-maximizing law at fixed matching marginals

Let $G$ be a finite loopless multigraph with labelled edges. Write $\mathcal M$ for its perfect matchings: edge subsets containing exactly one incident edge at each vertex. Parallel edges have distinct labels. The perfect-matching polytope $P$ is the convex hull of their indicator vectors $\chi^M$.

For $x\in P$, let $\mathcal L(x)$ consist of the probability laws $p$ on $\mathcal M$ with $\sum_M p_M\chi^M=x$. Write $h(p)=-\sum_M p_M\log p_M$, using the natural logarithm and $0\log 0=0$, and put $H(x)=\sup_{p\in\mathcal L(x)} h(p)$. There is a law $p\in\mathcal L(x)$ with $h(p)=H(x)$, even if some edge marginals vanish.

## Depends on

- [Edges incident to a vertex](../../../graph-families-and-operations/finite-multigraphs/incident.md)
- [Labelled Perfect Matching Polytope](../labelled-perfect-matching-polytope.md)

## Proof depends on

- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Proof sketch

Writing $x$ as a convex combination of indicators gives a law in the fiber. The marginal map is linear and continuous, so its fiber over $x$ is closed in the compact probability simplex. The continuous function $h$ therefore takes its largest value on this nonempty compact fiber.

## Sources

- [Matching-law fibers, their nonemptiness and compactness](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Basic.lean#L82-L103).
- [Entropy conventions and continuity](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Entropy.lean#L18-L36); [the attainment theorem `maxMatchingEntropy_attained`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Entropy.lean#L141-L149).
