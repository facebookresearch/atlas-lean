# MRP is not non-contradictory

This page treats the supertree method MRP as a consensus method on profiles where it returns a unique tree. It asks whether its tree can contain a split that contradicts every input tree.

**Definitions.** A consensus method $\phi$ maps a profile $\mathcal P=(T_1,\dots,T_k)$ of unrooted phylogenetic $X$-trees to a single $X$-tree. A split $A|B$ of an unrooted tree is the bipartition of $X$ into two non-empty parts that you get by deleting one of its edges. Two splits $A|B$ and $\tilde A|\tilde B$ are compatible if at least one of $A\cap\tilde A$, $A\cap\tilde B$, $B\cap\tilde A$, $B\cap\tilde B$ is empty. A split is compatible with a tree if it is compatible with every split of that tree.

- $\phi$ is **non-contradictory** if every split of $\phi(\mathcal P)$ is compatible with at least one input tree.
- Every non-trivial split $A|B$ of a tree $T_i$ (both parts with at least two taxa) gives a binary character on $X$, with one state on $A$ and the other on $B$. $\mathcal B(\mathcal P)$ is the multiset of these characters over all $T_i$, and a split shared by several trees is counted once per tree.
- An **MRP** (matrix representation with parsimony) tree of $\mathcal P$ is a maximum parsimony tree for $\mathcal B(\mathcal P)$. This is a tree that minimizes the total number of state changes along its edges that are necessary to realize all characters of $\mathcal B(\mathcal P)$. MRP is read as a consensus method on the profiles for which this tree is unique.

**Theorem.** MRP is not non-contradictory.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Theorem 3.7, <https://doi.org/10.48550/arXiv.2102.04502>.
