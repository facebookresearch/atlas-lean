# Characterization of pre-k-ary clustering systems

Which clustering systems arise as the cluster systems of directed acyclic graphs in which every set of at most k leaves has a unique least common ancestor? This page answers that question through the closure function of the set system.

**Setting.** Let $G$ be a directed acyclic graph (a model of a phylogenetic network) with vertex set $V(G)$, leaf set $X$ (vertices of out-degree $0$), ancestor order $x \preceq y$ ($y$ is an ancestor of $x$), and cluster $\mathcal C(v) = \{x \in X : x \preceq v\}$ of each vertex $v$; $\mathscr C_G = \{\mathcal C(v) : v \in V(G)\}$ is its clustering system. A **least common ancestor** of $Y \subseteq V(G)$ is a $\preceq$-minimal common ancestor of $Y$; write $\mathrm{lca}(Y)$ when there is exactly one (we then say $\mathrm{lca}(Y)$ is defined). For $k \ge 2$ let $X^{(k)}$ be the nonempty subsets of $X$ of size at most $k$. $G$ has the **$k$-$\mathrm{lca}$-property** if $\mathrm{lca}(U)$ is defined for every $U \in X^{(k)}$.

For a set system $\mathscr C$ on $X$ (a family of subsets of $X$), the closure is $\mathrm{cl}(A) = \bigcap\{C \in \mathscr C : A \subseteq C\}$ for $A \subseteq X$; $\mathscr C$ is **pre-$k$-ary** if $\mathrm{cl}(U) \in \mathscr C$ for all $U \in X^{(k)}$. A set system of nonempty subsets of $X$ is a **clustering system** if it contains $X$ and every singleton. The **Hasse diagram** of a set system $\mathscr C$ is the DAG with vertex set $\mathscr C$ and an edge from $A$ to $B$ whenever $B \subsetneq A$ and no $C \in \mathscr C$ satisfies $B \subsetneq C \subsetneq A$.

**Theorem.** A clustering system $\mathscr C$ is pre-$k$-ary if and only if $\mathscr C = \mathscr C_G$ for some DAG $G$ with the $k$-$\mathrm{lca}$-property (e.g. its Hasse diagram).

## Expansion

If LCAs of small leaf sets are unique, the cluster of $\mathrm{lca}(U)$ is the smallest cluster containing $U$, i.e. the closure, which is therefore itself a cluster (pre-$k$-ary). Conversely, in the Hasse diagram of a pre-$k$-ary system, two distinct minimal common ancestors of $U$ would have overlapping clusters both containing $\mathrm{cl}(U)$, and the vertex with cluster $\mathrm{cl}(U)$ would lie strictly below both, contradicting minimality.

## Sources

- Ameera Vaheeda Shanavas, Manoj Changat, Marc Hellmuth and Peter F. Stadler, "Unique Least Common Ancestors and Clusters in Directed Acyclic Graphs", Lecture Notes in Computer Science (2024), 148–161, <https://doi.org/10.1007/978-3-031-52213-0_11>; numbering as in arXiv:2309.13634: Theorem thm:char-pre-k-ary (Section 3).
