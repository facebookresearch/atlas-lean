# Greedy tree at bf = 0 is a minimum spanning tree

This page is about the balanced greedy tree, a rule for growing model dendrites that attaches carrier points one at a time to a tree rooted at the soma. It covers the case where the balancing factor is zero and asks how much total cable the resulting tree uses.

**Setting.** Let $r \in \mathbb{R}^d$ be a root (the soma) and $P = \{p_1, \dots, p_m\} \subset \mathbb{R}^d \setminus \{r\}$ a finite set of distinct carrier points (target locations drawn from the density profile of the neuron's spanning field). Fix a balancing factor $\mathrm{bf} \ge 0$. The *balanced greedy tree* is built as follows. Start with the tree $T_0$ whose only node is $r$, with path length $\mathrm{PL}(r) = 0$. At step $j$, for every unconnected point $p$ and every tree node $v$ define

$$c(p, v) = \|p - v\| + \mathrm{bf}\cdot\bigl(\mathrm{PL}(v) + \|p - v\|\bigr),$$

the wiring cost of the new segment plus $\mathrm{bf}$ times the path length from the root to $p$ through $v$. Here $\|\cdot\|$ is the Euclidean norm. Choose a pair $(p, v)$ minimizing $c$, add the edge $v \to p$, set $\mathrm{PL}(p) = \mathrm{PL}(v) + \|p - v\|$, and repeat until all points are connected. The result is a tree rooted at $r$, directed away from the root.

**Proposition.** Let $\mathrm{bf} = 0$. The procedure is Prim's algorithm on the complete Euclidean graph on $\{r\} \cup P$, so its output is a Euclidean minimum spanning tree: it minimizes total cable length $\sum_{\text{edges}} \|p - v\|$ among all trees spanning $\{r\} \cup P$.

## Depends on

None.

## Proof depends on

- [Prim's tree is a minimum spanning tree](../../../../../ComputerScience/approximation-algorithms/double-tree-approximation-for-metric-tsp/prim-tree-is-minimum-spanning-tree.md)

## Expansion

With $\mathrm{bf} = 0$ the selected pair minimizes $\|p - v\|$ over unconnected $p$ and connected $v$, which is exactly Prim's rule started at $r$. Numbering the points of $\{r\} \cup P$ and taking the costs $d(u, v) = \tfrac12\|u - v\|$ makes the edge weight $d(u, v) + d(v, u) = \|u - v\|$ of [Prim's tree is a minimum spanning tree](../../../../../ComputerScience/approximation-algorithms/double-tree-approximation-for-metric-tsp/prim-tree-is-minimum-spanning-tree.md) exactly the Euclidean edge length, so that result gives minimality of total cable length.

## Sources

- H. Cuntz, F. Forstner, A. Borst, M. Häusser, "One rule to grow them all: a general theory of neuronal branching and its practical application", PLoS Computational Biology 6 (2010) e1000877, Results, "Optimized graphs for implementing Cajal's laws" (Fig. 2B, left) and Methods, "Extended minimum spanning tree", <https://doi.org/10.1371/journal.pcbi.1000877> (PMC2916857).
- R. C. Prim, "Shortest connection networks and some generalizations", Bell System Technical Journal 36 (1957) 1389–1401, <https://doi.org/10.1002/j.1538-7305.1957.tb01515.x>.
