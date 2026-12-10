# MRC is co-Pareto

This page treats the supertree method MRC as a consensus method on profiles where it returns a unique tree. It asks whether every split of its tree occurs in some input tree.

**Definitions.** A consensus method $\phi$ maps a profile $\mathcal P=(T_1,\dots,T_k)$ of unrooted phylogenetic $X$-trees to a single $X$-tree. A split $A|B$ of an unrooted tree is the bipartition of $X$ into two non-empty parts that you get by deleting one of its edges. A tree displays its splits. Two splits $A|B$ and $\tilde A|\tilde B$ are compatible if at least one of $A\cap\tilde A$, $A\cap\tilde B$, $B\cap\tilde A$, $B\cap\tilde B$ is empty.

- $\phi$ is **co-Pareto** if every split of $\phi(\mathcal P)$ is displayed by at least one input tree.
- Every non-trivial split $A|B$ of a tree $T_i$ (both parts with at least two taxa) gives a binary character on $X$, with one state on $A$ and the other on $B$. $\mathcal B(\mathcal P)$ is the multiset of these characters over all $T_i$, and a split shared by several trees is counted once per tree. Two characters are compatible if their splits are compatible.
- An **MRC** (matrix representation with compatibility) tree of $\mathcal P$ is the tree whose splits are those of a maximum-size compatible sub-multiset of $\mathcal B(\mathcal P)$. MRC is read as a consensus method on the profiles for which this tree is unique.

**Theorem.** MRC is co-Pareto.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Theorem 3.8, <https://doi.org/10.48550/arXiv.2102.04502>.
