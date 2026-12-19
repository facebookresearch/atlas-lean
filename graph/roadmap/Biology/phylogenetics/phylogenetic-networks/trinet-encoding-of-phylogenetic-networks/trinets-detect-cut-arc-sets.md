# Trinets detect cut-arc sets

This page asks whether the leaf sets that hang below the cut-arcs of a recoverable binary phylogenetic network can be recognised from the trinets the network exhibits, that is, from the networks it induces on three leaves at a time.

Let $X$ be a finite set with $|X| \ge 2$. A **rooted phylogenetic network** on $X$ is a directed acyclic graph with a single vertex of in-degree $0$ (the root) whose out-degree-$0$ vertices (the leaves) are bijectively labelled by $X$, and which has no vertex of in-degree $1$ and out-degree $1$ (no subdivision vertices) and a root of out-degree at least $2$ (no unary root stem). These are the source's networks; a graph with a subdivision vertex or a root stem is not a network here, which matters because suppressing such vertices does not change any exhibited trinet. It is **binary** if every vertex has in-degree and out-degree at most $2$ and every vertex of in-degree $2$ (a reticulation) has out-degree $1$. Write $u \le_N v$ if there is a directed path from $u$ to $v$ (or $u = v$); a vertex $x$ lies *below* $v$ if $v \le_N x$.

**Biconnected components and recoverability.** A *biconnected component* of $N$ is a maximal connected subgraph whose underlying undirected graph has no cut-vertex. An arc is a *cut-arc* if deleting it disconnects the underlying undirected graph; each cut-arc is a trivial biconnected component, and the other biconnected components are *nontrivial*. An *outgoing arc* of a nontrivial biconnected component $B$ is an arc $(u, v)$ with $u$ in $B$ and $v$ not in $B$. A nontrivial biconnected component $B$ is *strongly redundant* if it has exactly one outgoing arc $(u, v)$ and every leaf lies below $v$. $N$ is **recoverable** if it has no strongly redundant biconnected component.

**Exhibited trinets.** For $A \subseteq X$, the *lowest stable ancestor* $\mathrm{LSA}(A)$ is the vertex $w \notin A$ through which every root-to-$x$ path passes for all $x \in A$, chosen lowest. For $\{x, y, z\} \subseteq X$, the **trinet on $\{x, y, z\}$ exhibited by $N$** is obtained by deleting every vertex not on a path from $\mathrm{LSA}(\{x, y, z\})$ to $x$, $y$ or $z$, then repeatedly suppressing in-degree-$1$ out-degree-$1$ vertices and parallel arcs and deleting an in-degree-$0$ out-degree-$1$ root, so that the result is again a rooted phylogenetic network on $\{x, y, z\}$ in the above sense.

**Cut-arc sets.** $A \subseteq X$ is a **CA-set** of $N$ if there is a cut-arc $(u, v)$ with $A = \{x \in X : v \le_N x\}$.

**Theorem.** Let $N$ be a recoverable binary phylogenetic network on $X$ and $\emptyset \ne A \subsetneq X$. Then $A$ is a CA-set of $N$ if and only if $|A| = 1$, or for all $z \in X \setminus A$ and all distinct $x, y \in A$, the pair $\{x, y\}$ is a CA-set of the trinet on $\{x, y, z\}$ exhibited by $N$.

## Expansion

If $A$ is the leaf set below a cut-arc $(u, v)$, every trinet containing two leaves of $A$ and one outside leaf inherits the cut-arc (restriction preserves CA-sets), which gives the forward direction. Conversely, the trinet conditions force all leaves of $A$ to hang below a common arc whose removal separates them from every other leaf; recoverability rules out the strongly redundant components that could hide this arc.

## Sources

- L. van Iersel and V. Moulton, "Trinets encode tree-child and level-2 phylogenetic networks", Journal of Mathematical Biology 68 (2014), <https://doi.org/10.1007/s00285-013-0683-5>. Section 3, Theorem 1.
