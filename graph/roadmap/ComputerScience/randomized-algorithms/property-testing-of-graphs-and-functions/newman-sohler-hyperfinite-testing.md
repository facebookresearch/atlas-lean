# Newman–Sohler: every property of hyperfinite graphs is testable

Newman and Sohler proved that every property of bounded-degree graphs that is contained in a hyperfinite class is testable with a number of queries independent of the graph size, on all bounded-degree inputs; consequently every property is testable on inputs promised to come from a hyperfinite class, such as bounded-degree planar graphs.

**Theorem (Newman and Sohler, 2013).** Fix $d \ge 1$ and work in the bounded-degree model: graphs on $[n]$ of maximum degree at most $d$, incidence-list queries, and $G$ is *$\varepsilon$-far* from a property $\Pi$ (a set of graphs closed under isomorphism) if $|E(G) \,\triangle\, E(G')| \gt \varepsilon d n$ for every graph $G'$ on $[n]$ in $\Pi$ of maximum degree at most $d$, every graph being $\varepsilon$-far when there is no such $G'$. A class $\mathcal{C}$ of such graphs is *hyperfinite* with function $k$ if for every $\varepsilon \gt 0$ every $G \in \mathcal{C}$ can be split into connected components of at most $k(\varepsilon)$ vertices by deleting at most $\varepsilon d |V(G)|$ edges. (a) For every hyperfinite class $\mathcal{C}$, every property $\Pi \subseteq \mathcal{C}$ and every $\varepsilon \gt 0$, there is a tester with query complexity $q(\varepsilon, d, \Pi)$ independent of $n$ that, for every input graph of maximum degree at most $d$ (not necessarily in $\mathcal{C}$), accepts with probability at least $2/3$ if $G \in \Pi$ and rejects with probability at least $2/3$ if $G$ is $\varepsilon$-far from $\Pi$. (b) Consequently, for every hyperfinite class $\mathcal{C}$ and every property $\Pi$, applying (a) to $\Pi \cap \mathcal{C}$ gives a tester for inputs promised to lie in $\mathcal{C}$: it accepts every $G \in \Pi \cap \mathcal{C}$ and rejects every $G \in \mathcal{C}$ that is $\varepsilon$-far from $\Pi \cap \mathcal{C}$ (in particular every $G \in \mathcal{C}$ that is $\varepsilon$-far from $\Pi$), each with probability at least $2/3$. The target in (b) is $\Pi \cap \mathcal{C}$ restricted to the input's vertex count, not $\Pi$ itself.

## Expansion

Use the query-complexity convention, allowing nonuniform reference profiles for the property at each size. If no promised member of that size exists, reject immediately. The basic tool compares graphs through the frequency vector of their isomorphism types of rooted neighbourhoods of bounded radius. For two graphs in the same hyperfinite class $\mathcal{C}$ on the same number of vertices, close frequency vectors imply small edit distance after relabelling the vertices of one of them; this lemma needs both graphs to lie in $\mathcal{C}$, which is why the target property must be contained in $\mathcal{C}$ (in (b), the target is $\Pi \cap \mathcal{C}$). Newman and Sohler prove it using a partition oracle, a local procedure that, for a graph in $\mathcal{C}$, deletes few edges so that every component becomes small and answers queries about the component of a vertex with few probes. The tester estimates the frequency vector of the input by sampling and exploring neighbourhoods, and accepts if and only if the estimate is close to the frequency vector of some $n$-vertex member of $\Pi$ (no member leads to rejection). For an input outside $\mathcal{C}$ that is $\varepsilon$-far from $\Pi$, the source shows that its frequency vector is still far from the frequency vectors of all $n$-vertex members of $\Pi$, so the tester rejects it; this step does not assume that the input lies in $\mathcal{C}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Hyperfinite classes of bounded-degree graphs and partition oracles.
- Neighbourhood frequency vectors, their estimation by sampling, and the lemma that close frequency vectors of two graphs of the same hyperfinite class imply small edit distance after relabelling.
- The source's argument that inputs far from $\Pi \subseteq \mathcal{C}$ have frequency vectors far from those of members of $\Pi$, without assuming the input lies in $\mathcal{C}$.
- The bounded-degree testing model with the distance convention, including the convention for empty targets.

## Depends on

- [Bounded-degree graph property testing model](bounded-degree-graph-property-testing-model.md)

## Proof depends on

- [Bounded-degree graph property testing model](bounded-degree-graph-property-testing-model.md)

## Sources

- I. Newman and C. Sohler, “Every Property of Hyperfinite Graphs Is Testable”, *SIAM Journal on Computing* 42(3) (2013), 1095–1112, [doi:10.1137/120890946](https://doi.org/10.1137/120890946) (main theorem: testability of every property contained in a hyperfinite class, and the resulting testability of every property on inputs from a hyperfinite class).
