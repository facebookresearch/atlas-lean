# Infinitely many regular, monotonic, non-contradictory methods

This page asks how many consensus methods have all three desirable properties: regular, monotonic and non-contradictory. It also asks whether these properties single out a few established methods.

**Definitions.** A consensus method $\phi$ maps a profile $\mathcal P=(T_1,\dots,T_k)$ of phylogenetic $X$-trees (all rooted or all unrooted, all on the same taxon set $X$) to a single $X$-tree. A cluster of a rooted tree is the set of leaves of one of its pendant subtrees. A split $A|B$ of an unrooted tree is the bipartition of $X$ into two non-empty parts that you get by deleting one of its edges. Write $T\preceq T'$ ($T'$ refines $T$) if every cluster (rooted case) or split (unrooted case) of $T$ is a cluster/split of $T'$. Two clusters $c_1,c_2$ are compatible if $c_1\subseteq c_2$, $c_2\subseteq c_1$ or $c_1\cap c_2=\emptyset$. Two splits $A|B$ and $\tilde A|\tilde B$ are compatible if at least one of $A\cap\tilde A$, $A\cap\tilde B$, $B\cap\tilde A$, $B\cap\tilde B$ is empty. A cluster (split) is compatible with a tree if it is compatible with every cluster (split) of that tree.

- $\phi$ is **monotonic** if, for profiles $\mathcal P=(T_1,\dots,T_k)$ and $\mathcal P'=(T_1',\dots,T_k')$, $T_i\preceq T_i'$ for all $i$ implies $\phi(\mathcal P)\preceq\phi(\mathcal P')$.
- $\phi$ is **non-contradictory** if every cluster (split) of $\phi(\mathcal P)$ is compatible with at least one input tree.
- $\phi$ is **regular** (in the sense of Bryant, Francis and Steel) if it has three properties. It is unanimous: $\phi(T,\dots,T)=T$ for every tree $T$. It is anonymous: reordering the trees of a profile does not change the output. It is neutral: relabelling the taxa by a permutation $\pi$ of $X$ relabels the output, so $\phi(\pi(T_1),\dots,\pi(T_k))=\pi(\phi(\mathcal P))$.

**Theorem.** Infinitely many consensus methods are regular, monotonic and non-contradictory.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), theorem stated after Lemma 3.17 in Section 3 (infinitely many consensus methods other than strict and MR are regular, monotonic and non-contradictory), <https://doi.org/10.48550/arXiv.2102.04502>.
