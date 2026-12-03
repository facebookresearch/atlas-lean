# Pivot recurrence for counting consistent subgraphs of a DAG

Let $G$ be a directed graph on a finite vertex set $V$, with each edge pointing from a parent to a child. A set $S \subseteq V$ is **consistent** if it contains every parent of each of its vertices. For $B \subseteq V$, let $\mathrm{cdag}(G[B])$ be the number of sets $S \subseteq B$ that are consistent in the subgraph induced on $B$, that is, such that every parent in $B$ of a vertex of $S$ lies in $S$, and write $\mathrm{cdag}(G) = \mathrm{cdag}(G[V])$ for the number of consistent sets, the empty set included. For $u \in V$, let $D^+(u)$ be the set of vertices reachable from $u$ by a directed path, and $A^+(u)$ the set of vertices from which $u$ is reachable, both with $u$ itself.

**Theorem (pivot decomposition).** For every vertex $u$,

$$\mathrm{cdag}(G) = \mathrm{cdag}\big(G[V \setminus D^+(u)]\big) + \mathrm{cdag}\big(G[V \setminus A^+(u)]\big).$$

## Remarks

In the source (Peng, Jiang and Radivojac, Sections 3.2, 3.3 and 4.1), an ontology is a finite directed acyclic graph $O = (V, E)$ with edges pointing from general to specific concepts, possibly with several roots and possibly disconnected; the induced subgraph $O[S]$ is consistent if $v \in S$ and $(u, v) \in E$ imply $u \in S$ (the true-path rule), and $O[-S]$ is the subgraph induced by $V \setminus S$. Section 4.4 states the decomposition as Equation (1), $\mathrm{cdag}(O) = \mathrm{cdag}(O[-D^+(u)]) + \mathrm{cdag}(O[-A^+(u)])$, from Lemmas 4.1 and 4.2: the consistent sets omitting $u$ are those of $O[-D^+(u)]$, and those containing $u$ correspond to those of $O[-A^+(u)]$. The theorem holds for every finite directed graph, acyclic or not, and a set contains every parent of each of its vertices exactly when it contains every ancestor of each of them, so the consistent sets are the up-closed sets of the ancestor preorder, reachability by a directed path.

**Bounds.** If $\ell$ is the number of leaves, $2^\ell \le \mathrm{cdag}(O) \le 2^{|V|}$; a chain on $|V|$ vertices has $|V| + 1$ consistent subgraphs.

**Trees.** For a rooted tree, the number $c(v)$ of consistent subtrees of the subtree at $v$ satisfies

$$c(v) = 1 + \prod_{w \text{ child of } v} c(w),$$

and a forest's count is the product over its trees, giving a linear-time algorithm.

**Recursion.** Recursing with multi-parent pivots until the graph is a forest yields an exact algorithm with running time $T(n) \le T(n-1) + T(n-3) + f(n)$; it is polynomial when the number of multi-parent vertices is $O(\log n)$.

**Reverse graph.** $\mathrm{cdag}(O) = \mathrm{cdag}(O^R)$, where $O^R$ reverses every edge.

## Expansion

Split consistent sets by whether they contain $u$. If $u \notin S$, consistency forbids every descendant of $u$, and $S$ is exactly a consistent set of $O[-D^+(u)]$. If $u \in S$, consistency forces all of $A^+(u)$ into $S$, and $S \setminus A^+(u)$ is an arbitrary consistent set of $O[-A^+(u)]$, since its vertices' remaining ancestors lie outside $A^+(u)$. In a tree the children's subtrees are independent, which gives the product, plus one for the empty set. For the reverse graph, $S \mapsto V \setminus S$ maps up-closed sets of $O$ bijectively to up-closed sets of $O^R$. In biomedical ontologies such as the Gene Ontology the count measures the size of the space of possible annotations, and is used to quantify the entropy of concept annotation spaces.

## Sources

- Y. Peng, Y. Jiang, P. Radivojac, "Enumerating consistent sub-graphs of directed acyclic graphs: an insight into biomedical ontologies", Bioinformatics 34(13) (2018) i313, Sections 3.2–3.3, 4.1–4.4 and 5.2, Algorithms 1-2, Equation (1), <https://doi.org/10.1093/bioinformatics/bty268>, PMCID PMC6022688.
