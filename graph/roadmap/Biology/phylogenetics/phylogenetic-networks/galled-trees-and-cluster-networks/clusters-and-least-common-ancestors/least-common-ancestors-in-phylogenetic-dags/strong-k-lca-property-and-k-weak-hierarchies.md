# Strong k-lca-property and k-weak hierarchies

In a directed acyclic graph where every leaf set has a unique least common ancestor, when is that ancestor always the least common ancestor of at most k leaves taken from the set itself? This page answers that question through the clustering system of the graph.

**Setting.** Let $G$ be a directed acyclic graph (a model of a phylogenetic network) with vertex set $V(G)$, leaf set $X$ (vertices of out-degree $0$), ancestor order $x \preceq y$ ($y$ is an ancestor of $x$), and cluster $\mathcal C(v) = \{x \in X : x \preceq v\}$ of each vertex $v$; $\mathscr C_G = \{\mathcal C(v) : v \in V(G)\}$ is its clustering system. A **least common ancestor** of $Y \subseteq V(G)$ is a $\preceq$-minimal common ancestor of $Y$; write $\mathrm{lca}(Y)$ when there is exactly one (we then say $\mathrm{lca}(Y)$ is defined). Let $k \ge 2$. $G$ has the

- **$\mathrm{lca}$-property** if $\mathrm{lca}(A)$ is defined for every nonempty $A \subseteq X$;
- **strong $k$-$\mathrm{lca}$-property** if it has the $\mathrm{lca}$-property and for every nonempty $A \subseteq X$ there is a set $U \subseteq A$ with $1 \le |U| \le k$ such that $\mathrm{lca}(U) = \mathrm{lca}(A)$.

For a set system $\mathscr C$ on $X$ (a family of subsets of $X$), the closure is $\mathrm{cl}(A) = \bigcap\{C \in \mathscr C : A \subseteq C\}$ for $A \subseteq X$; $\mathscr C$ is a **$k$-weak hierarchy** if any $k+1$ members $A_1, \dots, A_{k+1}$ have $\bigcap_{i=1}^{k+1} A_i = \bigcap_{i \ne j} A_i$ for some $j$ (for $k = 2$, the weak hierarchies of Bandelt–Dress).

**Theorem.** $G$ has the strong $k$-$\mathrm{lca}$-property if and only if $G$ has the $\mathrm{lca}$-property and $\mathscr C_G$ is a $k$-weak hierarchy.

## Remarks

The source's claims beyond the statement above. For $k = 2$ this recovers the characterization of strong lca-networks by weak hierarchies (Shanavas, Changat, Hellmuth and Stadler 2024, Section 4).

## Sources

- Ameera Vaheeda Shanavas, Manoj Changat, Marc Hellmuth and Peter F. Stadler, "Unique Least Common Ancestors and Clusters in Directed Acyclic Graphs", Lecture Notes in Computer Science (2024), 148–161, <https://doi.org/10.1007/978-3-031-52213-0_11>; numbering as in arXiv:2309.13634: Section 2 (transit functions, closure, pre-$k$-ary systems, $k$-weak hierarchies), Definition 5 and Theorem 3 (Section 4).
