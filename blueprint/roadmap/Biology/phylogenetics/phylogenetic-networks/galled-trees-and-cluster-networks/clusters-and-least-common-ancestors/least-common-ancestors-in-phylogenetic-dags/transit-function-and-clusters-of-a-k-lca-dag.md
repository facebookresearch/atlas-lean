# Transit function and clusters of a k-lca DAG

What do unique least common ancestors of small leaf sets in a directed acyclic graph say about its clusters? This page compares the map that sends a small leaf set to the cluster of its least common ancestor with the closure function of the clustering system of the graph.

**Setting.** Let $G$ be a directed acyclic graph (a model of a phylogenetic network) with vertex set $V(G)$, leaf set $X$ (vertices of out-degree $0$), ancestor order $x \preceq y$ ($y$ is an ancestor of $x$), and cluster $\mathcal C(v) = \{x \in X : x \preceq v\}$ of each vertex $v$; $\mathscr C_G = \{\mathcal C(v) : v \in V(G)\}$ is its clustering system. A **least common ancestor** of $Y \subseteq V(G)$ is a $\preceq$-minimal common ancestor of $Y$; write $\mathrm{lca}(Y)$ when there is exactly one (we then say $\mathrm{lca}(Y)$ is defined). For $k \ge 2$ let $X^{(k)}$ be the nonempty subsets of $X$ of size at most $k$. $G$ has the **$k$-$\mathrm{lca}$-property** if $\mathrm{lca}(U)$ is defined for every $U \in X^{(k)}$.

For a set system $\mathscr C$ on $X$ (a family of subsets of $X$), the closure is $\mathrm{cl}(A) = \bigcap\{C \in \mathscr C : A \subseteq C\}$ for $A \subseteq X$; $\mathscr C$ is **pre-$k$-ary** if $\mathrm{cl}(U) \in \mathscr C$ for all $U \in X^{(k)}$. Write $2^X$ for the set of all subsets of $X$. A **$k$-ary transit function** on $X$ is a map $R : X^{(k)} \to 2^X$ with $U \subseteq R(U)$ for all $U$ and $R(\{x\}) = \{x\}$ for all $x \in X$; $R$ is **monotone** if $W \subseteq R(U)$ implies $R(W) \subseteq R(U)$ for all $U, W \in X^{(k)}$. The **canonical** $k$-ary transit function of a set system $\mathscr C$ is $R_{\mathscr C}(U) = \mathrm{cl}(U)$, $U \in X^{(k)}$, with the closure taken in $\mathscr C$.

**Proposition.** If $G$ has the $k$-$\mathrm{lca}$-property, then $R_G(U) = \mathcal C(\mathrm{lca}(U))$ is a monotone $k$-ary transit function equal to the canonical function $R_{\mathscr C_G}(U) = \mathrm{cl}(U)$, and $\mathscr C_G$ is pre-$k$-ary.

## Expansion

If LCAs of small leaf sets are unique, the cluster of $\mathrm{lca}(U)$ is the smallest cluster containing $U$, i.e. the closure, which is therefore itself a cluster (pre-$k$-ary).

## Sources

- Ameera Vaheeda Shanavas, Manoj Changat, Marc Hellmuth and Peter F. Stadler, "Unique Least Common Ancestors and Clusters in Directed Acyclic Graphs", Lecture Notes in Computer Science (2024), 148–161, <https://doi.org/10.1007/978-3-031-52213-0_11>; numbering as in arXiv:2309.13634: Proposition prop:klca-implications (Section 3).
