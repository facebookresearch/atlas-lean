# Monotonic, non-contradictory implies co-Pareto

This page looks at a consensus method that is both monotonic and non-contradictory. It asks whether every cluster (split) of its output must already occur in some input tree.

**Definitions.** A consensus method $\phi$ maps a profile $\mathcal P=(T_1,\dots,T_k)$ of phylogenetic $X$-trees (all rooted or all unrooted, all on the same taxon set $X$) to a single $X$-tree. A cluster of a rooted tree is the set of leaves of one of its pendant subtrees. A split $A|B$ of an unrooted tree is the bipartition of $X$ into two non-empty parts that you get by deleting one of its edges. A tree displays its clusters (splits). Write $T\preceq T'$ ($T'$ refines $T$) if every cluster (rooted case) or split (unrooted case) of $T$ is a cluster/split of $T'$. Two clusters $c_1,c_2$ are compatible if $c_1\subseteq c_2$, $c_2\subseteq c_1$ or $c_1\cap c_2=\emptyset$. Two splits $A|B$ and $\tilde A|\tilde B$ are compatible if at least one of $A\cap\tilde A$, $A\cap\tilde B$, $B\cap\tilde A$, $B\cap\tilde B$ is empty. A cluster (split) is compatible with a tree if it is compatible with every cluster (split) of that tree.

- $\phi$ is **monotonic** if, for profiles $\mathcal P=(T_1,\dots,T_k)$ and $\mathcal P'=(T_1',\dots,T_k')$, $T_i\preceq T_i'$ for all $i$ implies $\phi(\mathcal P)\preceq\phi(\mathcal P')$.
- $\phi$ is **non-contradictory** if every cluster (split) of $\phi(\mathcal P)$ is compatible with at least one input tree. It is **co-Pareto** if every cluster (split) of $\phi(\mathcal P)$ is displayed by at least one input tree.

**Theorem.** Every monotonic, non-contradictory consensus method is co-Pareto.

## Expansion

The key lemma is this: any cluster $c\notin\mathcal C(T)$ that is compatible with $T$ can be contradicted by some refinement $T'$ of $T$. Here $\mathcal C(T)$ is the set of clusters of $T$. Suppose a monotonic method output a cluster absent from all input trees. Then you can refine the inputs to contradict that cluster. Monotonicity forces the output to keep the cluster, so the cluster is incompatible with every refined input. This violates non-contradiction, and so it proves the theorem.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Theorem 3.16, <https://doi.org/10.48550/arXiv.2102.04502>.
