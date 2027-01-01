# Strict k-lca-property and k-ary T-systems

Take a directed acyclic graph in which every set of at most k leaves has a unique least common ancestor. When is each cluster the cluster of a least common ancestor of at most k leaves? This page answers that question through the axioms of k-ary T-systems.

**Setting.** Let $G$ be a directed acyclic graph (a model of a phylogenetic network) with vertex set $V(G)$, leaf set $X$ (vertices of out-degree $0$), ancestor order $x \preceq y$ ($y$ is an ancestor of $x$), and cluster $\mathcal C(v) = \{x \in X : x \preceq v\}$ of each vertex $v$; $\mathscr C_G = \{\mathcal C(v) : v \in V(G)\}$ is its clustering system. A **least common ancestor** of $Y \subseteq V(G)$ is a $\preceq$-minimal common ancestor of $Y$; write $\mathrm{lca}(Y)$ when there is exactly one (we then say $\mathrm{lca}(Y)$ is defined). For $k \ge 2$ let $X^{(k)}$ be the nonempty subsets of $X$ of size at most $k$. $G$ has the **$k$-$\mathrm{lca}$-property** if $\mathrm{lca}(U)$ is defined for every $U \in X^{(k)}$. $G$ satisfies **(CL)** if $\mathrm{lca}(\mathcal C(v))$ is defined for every vertex $v$, and has the **strict $k$-$\mathrm{lca}$-property** if it has the $k$-$\mathrm{lca}$-property, satisfies (CL), and for every vertex $w$ there is $U \in X^{(k)}$ with $\mathrm{lca}(\mathcal C(w)) = \mathrm{lca}(U)$.

For a set system $\mathscr C$ on $X$ (a family of subsets of $X$), the closure is $\mathrm{cl}(A) = \bigcap\{C \in \mathscr C : A \subseteq C\}$ for $A \subseteq X$; $\mathscr C$ is **pre-$k$-ary** if $\mathrm{cl}(U) \in \mathscr C$ for all $U \in X^{(k)}$. A set system $\mathscr C$ of nonempty subsets of $X$ is a **$k$-ary $\mathscr T$-system** if (KS) it contains every singleton, (KR) every $C \in \mathscr C$ contains some $T$ with $|T| \le k$ such that $T \subseteq C'$ implies $C \subseteq C'$ for all $C' \in \mathscr C$, and (KC) it is pre-$k$-ary.

**Proposition.** A DAG $G$ with the $k$-$\mathrm{lca}$-property has the strict $k$-$\mathrm{lca}$-property if and only if $\mathscr C_G$ is a $k$-ary $\mathscr T$-system.

## Sources

- Ameera Vaheeda Shanavas, Manoj Changat, Marc Hellmuth and Peter F. Stadler, "Unique Least Common Ancestors and Clusters in Directed Acyclic Graphs", Lecture Notes in Computer Science (2024), 148–161, <https://doi.org/10.1007/978-3-031-52213-0_11>; numbering as in arXiv:2309.13634: Section 2 (transit functions, closure, pre-$k$-ary systems, $k$-weak hierarchies), Definition 4 and Proposition 4 (Section 4).
