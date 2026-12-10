# Down-set graph paths and linear extensions

Experimental time series give a partial order on extremal events, and each of its linear extensions is a plausible order of events. This page is about the down-set graph of a finite poset and the question of how its root-to-leaf paths relate to the linear extensions of the order.

**Setting.** Let $(P,<)$ be a finite partially ordered set. A *down-set* (order ideal) of $P$ is a subset $A \subseteq P$ such that $a \in A$ and $b < a$ imply $b \in A$. The *down-set graph* of $P$ is the directed graph whose vertices are the down-sets of $P$, with an edge $A \to A'$ when $A \subsetneq A'$ and no down-set $A''$ satisfies $A \subsetneq A'' \subsetneq A'$; so its edges add one element. A *linear extension* of $<$ is a total order $<'$ on $P$ such that $a < b$ implies $a <' b$. A *root* is a vertex with no incoming edge, a *leaf* is a vertex with no outgoing edge, and a root-to-leaf path is a directed path from a root to a leaf.

**Theorem.** The down-set graph of a finite poset $(P,<)$ is a directed acyclic graph with unique root $\emptyset$ and unique leaf $P$, and its root-to-leaf paths are in bijection with the linear extensions of $<$.

## Sources

- Bree Cummins, Tomas Gedeon, Shaun Harker and Konstantin Mischaikow, "Model Rejection and Parameter Reduction via Time Series", SIAM Journal on Applied Dynamical Systems 17 (2018), 1589–1616, <https://doi.org/10.1137/17m1134548>; numbering as in arXiv:1706.04234: Theorem 2.5.
