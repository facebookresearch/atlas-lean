# Critical bond percolation has no infinite cluster

Take an infinite vertex set with [labelled unoriented bonds](labelled-independent-bond-law.md). The full connectivity graph is connected, each vertex is incident to only finitely many bond labels, and the group of vertex and bond relabellings preserving incidence has finitely many vertex orbits. Different labels can have the same unordered endpoints; loops do not change connectivity. Retain each label independently with probability $p\in[0,1]$.

Let $A$ be the event that there exists an infinite open cluster anywhere in the graph, and let $p_c=\inf\{p\in[0,1]: P_p(A)>0\}$. If $p_c<1$, then

$$P_{p_c}(A)=0.$$

An open cluster uses finite open paths, allowing a path of length zero. The parameter $p$ governs each labelled bond, not one edge per unordered pair of endpoints. A reduction to simple-graph bond percolation must account for parallel labels.

## Depends on

- [Independent bonds with separate edge labels](labelled-independent-bond-law.md)

## Proof depends on

- [Rootwise null events for infinite bond clusters](rootwise-null-events-for-infinite-bond-clusters.md)

The obstruction and graph classification steps in the cited proof. Starting from positive probability of an infinite critical cluster, that proof constructs an orbit graph with polynomial growth bounds at arbitrarily large scales but without the indicated virtually nilpotent quotient. It then applies the classification that contradicts this obstruction. No such classification statement is asserted as a separate result here.

## Expansion

Keep the incidence-preserving relabellings, not just automorphisms of the simple graph. Track where $p_c<1$ is used. The named solution proves the nullity of the existence event; [the rootwise criterion](rootwise-null-events-for-infinite-bond-clusters.md) explains its relation to null events at individual vertices. Neither a limit from below nor a single root in one of several orbits establishes the theorem on its own.

## Sources

- [Named Lean proof `OAI.CriticalPercolation.BondGraph.no_percolation_at_criticality`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalPercolation/Main.lean#L190-L206) and [comparator statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CriticalPercolation.lean#L9-L57), at the fixed release.
- [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CriticalPercolation.json) and [recorded comparator and kernel checks](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json), `CriticalPercolation` entry.
- [Earlier pinned statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CriticalPercolation.lean#L50-L59) and [scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/213.md).
- [Accompanying manuscript: No percolation at criticality on quasi-transitive graphs](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/No-percolation-at-criticality-on-quasi-transitive-graphs-September-24-2026/paper.pdf).
- [Background: Benjamini and Schramm, Percolation beyond Z^d, many questions and a few answers](https://doi.org/10.1214/ecp.v1-978).
