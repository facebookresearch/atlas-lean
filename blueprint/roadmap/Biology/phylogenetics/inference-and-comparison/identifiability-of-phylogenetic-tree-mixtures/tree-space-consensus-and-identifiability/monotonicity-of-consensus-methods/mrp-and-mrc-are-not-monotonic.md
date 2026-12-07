# MRP and MRC are not monotonic

This page treats two supertree methods, MRP and MRC, as consensus methods on profiles where they return a unique tree. It asks whether refining the input trees can only refine their output.

**Definitions.** A consensus method $\phi$ maps a profile $\mathcal P=(T_1,\dots,T_k)$ of unrooted phylogenetic $X$-trees to a single $X$-tree. A split $A|B$ of an unrooted tree is the bipartition of $X$ into two non-empty parts that you get by deleting one of its edges. Write $T\preceq T'$ ($T'$ refines $T$) if every split of $T$ is a split of $T'$. Two splits $A|B$ and $\tilde A|\tilde B$ are compatible if at least one of $A\cap\tilde A$, $A\cap\tilde B$, $B\cap\tilde A$, $B\cap\tilde B$ is empty.

- $\phi$ is **monotonic** if, for profiles $\mathcal P=(T_1,\dots,T_k)$ and $\mathcal P'=(T_1',\dots,T_k')$, $T_i\preceq T_i'$ for all $i$ implies $\phi(\mathcal P)\preceq\phi(\mathcal P')$.
- Every non-trivial split $A|B$ of a tree $T_i$ (both parts with at least two taxa) gives a binary character on $X$, with one state on $A$ and the other on $B$. $\mathcal B(\mathcal P)$ is the multiset of these characters over all $T_i$, and a split shared by several trees is counted once per tree. Two characters are compatible if their splits are compatible.
- An **MRP** (matrix representation with parsimony) tree of $\mathcal P$ is a maximum parsimony tree for $\mathcal B(\mathcal P)$. This is a tree that minimizes the total number of state changes along its edges that are necessary to realize all characters of $\mathcal B(\mathcal P)$.
- An **MRC** (matrix representation with compatibility) tree of $\mathcal P$ is the tree whose splits are those of a maximum-size compatible sub-multiset of $\mathcal B(\mathcal P)$.

MRP and MRC are defined for unrooted trees. They are read as consensus methods on the profiles for which their tree is unique.

**Theorem.** The supertree methods MRP (matrix representation with parsimony) and MRC (matrix representation with compatibility) are not monotonic.

## Expansion

Counterexamples on four or five taxa show that the matrix-representation methods can produce a consensus tree that a later refinement of the inputs contradicts.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Theorem 3.5, <https://doi.org/10.48550/arXiv.2102.04502>.
