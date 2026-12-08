# Acyclic networks as surjective images of stars

This page concerns surjective digraph maps between phylogenetic $X$-networks whose fibers need not be connected. It asks how much such a map constrains the shape of its source.

**Setting.** For a finite taxon set $X$, an **$X$-network** $N=(V,A,r,X)$ is a rooted digraph (it has a unique vertex $r$ of indegree $0$, the root, from which every vertex is reached by a directed path) whose leaves (vertices of outdegree $0$) are identified bijectively with $X$ and in which every vertex has a directed path to a leaf. An $X$-network is **acyclic** if it has no directed cycle. An **$X$-digraph map** $f:N\to N'$ between $X$-networks $N=(V,A,r,X)$ and $N'=(V',A',r',X)$ fixes the root and every leaf and sends each arc $(u,v)$ either to an arc $(f(u),f(v))$ of $N'$ or to a single vertex ($f(u)=f(v)$, the arc is collapsed). It is a **surjective digraph map** if it is surjective on vertices and arcs (every vertex of $N'$ is some $f(u)$, and every arc of $N'$ is $(f(u),f(v))$ for some arc $(u,v)$ of $N$). Its fibers $f^{-1}(v')=\{u\in V: f(u)=v'\}$ need not be connected. Then $N'$ is the image of $f$.

For a function $p$ from $X$ to the positive integers, the **star network** with leaf set $X$ and multiplicity $p$ is the directed multigraph with vertex set $X\cup\{r\}$, root $r$, and $p(x)$ arcs $(r,x)$ for each $x\in X$, with no other vertices or arcs. A **star** here means such a star network. A network is **homeomorphic** to a star network when it is obtained from it by inserting and suppressing vertices with exactly one incoming and one outgoing arc, so that each arc $(r,x)$ may become a directed path from $r$ to $x$.

**Theorem.** For a finite set $X$, every acyclic $X$-network is the image of a surjective digraph map from a network homeomorphic to a star with leaf set $X$.

## Sources

- Stephen J. Willson, "CSD Homomorphisms Between Phylogenetic Networks", arXiv (2010). Theorem 4.5. <https://doi.org/10.48550/arXiv.1005.2108>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 9(4) (2012), 1128–1138, <https://doi.org/10.1109/tcbb.2012.52>; the locator refers to the arXiv version.
