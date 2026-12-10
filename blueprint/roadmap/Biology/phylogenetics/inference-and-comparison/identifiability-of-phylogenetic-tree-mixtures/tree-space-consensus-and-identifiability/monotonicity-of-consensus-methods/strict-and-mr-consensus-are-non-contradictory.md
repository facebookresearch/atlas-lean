# Strict and MR consensus are non-contradictory

This page asks whether a tree returned by strict consensus or by majority-rule consensus can contain a cluster or split that contradicts every input tree.

**Definitions.** A consensus method $\phi$ maps a profile $\mathcal P=(T_1,\dots,T_k)$ of phylogenetic $X$-trees (all rooted or all unrooted, all on the same taxon set $X$) to a single $X$-tree. A cluster of a rooted tree is the set of leaves of one of its pendant subtrees. A split $A|B$ of an unrooted tree is the bipartition of $X$ into two non-empty parts that you get by deleting one of its edges. Two clusters $c_1,c_2$ are compatible if $c_1\subseteq c_2$, $c_2\subseteq c_1$ or $c_1\cap c_2=\emptyset$. Two splits $A|B$ and $\tilde A|\tilde B$ are compatible if at least one of $A\cap\tilde A$, $A\cap\tilde B$, $B\cap\tilde A$, $B\cap\tilde B$ is empty. A cluster (split) is compatible with a tree if it is compatible with every cluster (split) of that tree.

- $\phi$ is **non-contradictory** if every cluster (split) of $\phi(\mathcal P)$ is compatible with at least one input tree.
- The **strict consensus** tree $\mathtt{strict}(\mathcal P)$ has exactly the clusters (splits) present in all trees of $\mathcal P$.
- For $p>50$, the **majority-rule consensus** tree $\mathtt{MR}_p(\mathcal P)$ has exactly the clusters (splits) present in at least $p\%$ of the trees of $\mathcal P$.

**Proposition.** Strict consensus and majority-rule consensus $\mathtt{MR}_p$ ($p>50$) are non-contradictory.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Proposition 3.4, <https://doi.org/10.48550/arXiv.2102.04502>.
