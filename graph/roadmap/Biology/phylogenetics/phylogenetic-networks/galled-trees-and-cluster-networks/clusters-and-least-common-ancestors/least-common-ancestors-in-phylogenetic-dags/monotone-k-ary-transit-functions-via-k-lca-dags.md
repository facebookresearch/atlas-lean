# Monotone k-ary transit functions via k-lca DAGs

Which k-ary transit functions on a finite set can be read off the clusters of a directed acyclic graph in which every set of at most k leaves has a unique least common ancestor? This page answers that question in terms of the monotonicity axiom of transit functions.

**Setting.** Let $G$ be a directed acyclic graph (a model of a phylogenetic network) with vertex set $V(G)$, leaf set $X$ (vertices of out-degree $0$), ancestor order $x \preceq y$ ($y$ is an ancestor of $x$), and cluster $\mathcal C(v) = \{x \in X : x \preceq v\}$ of each vertex $v$; $\mathscr C_G = \{\mathcal C(v) : v \in V(G)\}$ is its clustering system. A **least common ancestor** of $Y \subseteq V(G)$ is a $\preceq$-minimal common ancestor of $Y$; write $\mathrm{lca}(Y)$ when there is exactly one (we then say $\mathrm{lca}(Y)$ is defined). For $k \ge 2$ let $X^{(k)}$ be the nonempty subsets of $X$ of size at most $k$. $G$ has the **$k$-$\mathrm{lca}$-property** if $\mathrm{lca}(U)$ is defined for every $U \in X^{(k)}$.

For a set system $\mathscr C$ on $X$ (a family of subsets of $X$), the closure is $\mathrm{cl}(A) = \bigcap\{C \in \mathscr C : A \subseteq C\}$ for $A \subseteq X$. Write $2^X$ for the set of all subsets of $X$. A **$k$-ary transit function** on $X$ is a map $R : X^{(k)} \to 2^X$ with $U \subseteq R(U)$ for all $U$ and $R(\{x\}) = \{x\}$ for all $x \in X$; its system of transit sets is $\mathscr C_R = \{R(U) : U \in X^{(k)}\}$, and $R$ is **monotone** if $W \subseteq R(U)$ implies $R(W) \subseteq R(U)$ for all $U, W \in X^{(k)}$. The **canonical** $k$-ary transit function of a set system $\mathscr C$ is $R_{\mathscr C}(U) = \mathrm{cl}(U)$, $U \in X^{(k)}$, with the closure taken in $\mathscr C$.

**Theorem.** A $k$-ary transit function $R$ is monotone if and only if there is a DAG $G$ with the $k$-$\mathrm{lca}$-property, $\mathscr C_G = \mathscr C_R$ and $R_{\mathscr C_G} = R$.

## Sources

- Ameera Vaheeda Shanavas, Manoj Changat, Marc Hellmuth and Peter F. Stadler, "Unique Least Common Ancestors and Clusters in Directed Acyclic Graphs", Lecture Notes in Computer Science (2024), 148–161, <https://doi.org/10.1007/978-3-031-52213-0_11>; numbering as in arXiv:2309.13634: Section 2 (transit functions, closure, pre-$k$-ary systems, $k$-weak hierarchies), Theorem 2 (Section 3).
