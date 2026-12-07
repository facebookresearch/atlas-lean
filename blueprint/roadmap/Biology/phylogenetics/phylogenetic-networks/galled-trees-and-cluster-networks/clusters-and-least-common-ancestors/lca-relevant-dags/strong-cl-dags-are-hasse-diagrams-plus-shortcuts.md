# Strong (CL) DAGs are Hasse diagrams plus shortcuts

This page describes the structure of the directed acyclic graphs in which every vertex is the unique least common ancestor of its own cluster. It compares such a graph with the Hasse diagram of its cluster set.

**Setting.** Let $G$ be a directed acyclic graph whose set of leaves (out-degree-$0$ vertices) is $X$. Write $u\preceq_G v$ if $v$ is an ancestor of $u$ (there is a directed path from $v$ to $u$, possibly of length $0$), and $C_G(v)=\{x\in X: x\preceq_G v\}$ for the cluster of $v$. The cluster set of $G$ is $\mathfrak{C}_G=\{C_G(v): v \text{ a vertex of } G\}$. For nonempty $A\subseteq X$, a common ancestor of $A$ is a vertex that is an ancestor of every element of $A$. $\mathrm{LCA}_G(A)$ is the set of $\preceq_G$-minimal common ancestors of $A$; if it has exactly one element, that element is $\mathrm{lca}_G(A)$.

**Definitions.**

- $G$ has *strong (CL)* if $v=\mathrm{lca}_G(C_G(v))$ for all $v$.
- For a set system $\mathfrak{C}$ on $X$, the Hasse diagram $\mathscr{H}(\mathfrak{C})$ is the DAG with vertex set $\mathfrak{C}$ and an arc from $A$ to $B$ whenever $B\subsetneq A$ and no $C\in\mathfrak{C}$ satisfies $B\subsetneq C\subsetneq A$. Its vertices $\{x\}$ are relabeled as the leaves $x$.
- $G$ is *regular* if $v\mapsto C_G(v)$ is an isomorphism onto the Hasse diagram of its cluster set $\mathfrak{C}_G$.
- An arc $(a,b)$ of a DAG is a *shortcut* if the DAG has a directed path from $a$ to $b$ that does not use $(a,b)$.
- In the statement, "is" means "is isomorphic to", and $\ell$ is the number of added arcs, each a shortcut of the resulting DAG.

**Theorem.** $G$ has strong (CL) if and only if it is the regular DAG $\mathscr{H}(\mathfrak{C}_G)$ with $\ell\ge 0$ shortcuts added.

## Expansion

Under strong (CL), ancestry is exactly cluster inclusion, so the DAG is the Hasse diagram of its clusters plus arcs implied by transitivity, i.e. shortcuts; removing them leaves the regular DAG.

## Sources

- Anna Lindeberg and Marc Hellmuth, "Simplifying and Characterizing DAGs and Phylogenetic Networks via Least Common Ancestor Constraints", Bulletin of Mathematical Biology 87 (2025), 44, <https://doi.org/10.1007/s11538-025-01419-z>; numbering as in arXiv:2411.00708: Theorem 4.8.
