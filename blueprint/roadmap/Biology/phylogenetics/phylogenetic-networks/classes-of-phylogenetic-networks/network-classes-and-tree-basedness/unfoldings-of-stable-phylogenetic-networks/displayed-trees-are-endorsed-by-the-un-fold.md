# Displayed trees are endorsed by the un-fold

This page relates two ways in which a phylogenetic tree can sit inside a phylogenetic network $N$ that need not be stable. The first is being displayed by $N$. The second is being endorsed by the un-fold of $N$, which is the multi-labelled tree of root paths of $N$. It asks whether the first implies the second.

**Setting.** Let $X$ be a finite set with $|X|\ge3$. A phylogenetic network $N$ on $X$ is a rooted DAG with leaf set $X$ in which non-leaf tree vertices (vertices of in-degree at most one) have out-degree two and hybrid vertices (in-degree at least two) have out-degree one. A phylogenetic tree on $X$ is a phylogenetic network on $X$ without hybrid vertices. A MUL-tree $\mathcal M=(M,\mu)$ on $X$ is a rooted tree $M$ with no vertex of in-degree and out-degree one, together with a labelling $\mu$ that gives every leaf exactly one label in $X$; here $\mu(x)$ is the non-empty set of leaves labelled $x$. Let $\pi^-(N)$ be the set of directed paths from the root of $N$ ending at tree vertices. The **un-fold** $\mathcal U(N)=(M,\mu)$ of $N$ is the multi-labelled tree (MUL-tree) whose vertices are the directed paths from the root of $N$ ending at tree vertices, with each leaf labelled by the endpoint of its path. Write $\Psi_N:\pi^-(N)\to V(M)$ for this bijection.

An **$X$-set** of $\mathcal M$ is a set $C$ of leaves containing exactly one leaf labelled $x$ for every $x\in X$. It spans a subtree $M_C^+$ (all vertices on paths from $r_C=\mathrm{lca}_M(C)$ to $C$). Suppressing its vertices of in-degree and out-degree one gives a phylogenetic tree $M_C$. A tree $T$ on $X$ is **endorsed** by $\mathcal M$ via $C$ if $T\cong M_C$. Write $\xi_C^+:V(M_C^+)\to V(M)$ for the map that sends each vertex of $M_C^+$ to itself as a vertex of $M$, and write $\xi_C$ for its restriction to the vertices of $M_C$. $N$ *displays* $T$ if a subgraph of $N$ is a subdivision of $T$, by an isomorphism that is the identity on $X$. Such an embedding gives a **path map** $P_T:V(T)\to\pi^-(N)$. It assigns to each vertex $v$ of $T$ a directed path from the root of $N$ to the vertex of $N$ that represents $v$, and inside the embedded subdivision of $T$ this path uses only its arcs. With $T$ identified with $M_C$, the set $C$ is chosen compatibly with $P_T$ when $\Psi_N\circ P_T=\xi_C$.

**Lemma.** If $T$ is displayed by a phylogenetic network $N$, then $T$ is endorsed by $\mathcal U(N)$ via some $X$-set $C$, which can be chosen compatibly with the path map of the embedding, that is, so that $\Psi_N\circ P_T=\xi_C$. The converse fails: a tree may be endorsed by the un-fold without being displayed, because two leaf paths of the endorsed tree may pass through the same vertex of $N$.

## Expansion

Vertices of $\mathcal U(N)$ are root paths of $N$. An $X$-set picks one root path per leaf, and the subtree $M_C^+$ is then a union of root paths. An embedding gives such paths.

## Sources

- Katharina T. Huber and Guillaume E. Scholz, "Phylogenetic networks that are their own fold-ups", arXiv (2018), Section 4 "Displaying and endorsing phylogenetic trees" (Lemma 4.1), <https://doi.org/10.48550/arXiv.1804.01841> Published version: Advances in Applied Mathematics 113 (2020) 101959, <https://doi.org/10.1016/j.aam.2019.101959>.
