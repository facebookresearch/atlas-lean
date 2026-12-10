# Loose, Adams and Aho consensus are not monotonic

This page asks whether loose (semi-strict), Adams and Aho consensus stay robust under refinement of the input trees. In other words, does refining the inputs always refine their consensus tree?

**Definitions.** A consensus method $\phi$ maps a profile $\mathcal P=(T_1,\dots,T_k)$ of phylogenetic $X$-trees (all rooted or all unrooted, all on the same taxon set $X$) to a single $X$-tree. A cluster of a rooted tree is the set of leaves of one of its pendant subtrees. A split $A|B$ of an unrooted tree is the bipartition of $X$ into two non-empty parts that you get by deleting one of its edges. Write $T\preceq T'$ ($T'$ refines $T$) if every cluster (rooted case) or split (unrooted case) of $T$ is a cluster/split of $T'$. Two clusters $c_1,c_2$ are compatible if $c_1\subseteq c_2$, $c_2\subseteq c_1$ or $c_1\cap c_2=\emptyset$. Two splits $A|B$ and $\tilde A|\tilde B$ are compatible if at least one of $A\cap\tilde A$, $A\cap\tilde B$, $B\cap\tilde A$, $B\cap\tilde B$ is empty. A cluster (split) is compatible with a tree if it is compatible with every cluster (split) of that tree.

- $\phi$ is **monotonic** if, for profiles $\mathcal P=(T_1,\dots,T_k)$ and $\mathcal P'=(T_1',\dots,T_k')$, $T_i\preceq T_i'$ for all $i$ implies $\phi(\mathcal P)\preceq\phi(\mathcal P')$.
- The **loose (semi-strict) consensus** tree $\mathtt{loose}(\mathcal P)$ has exactly the clusters (splits) that are present in at least one tree of $\mathcal P$ and compatible with every tree of $\mathcal P$.
- **Adams consensus** (rooted trees) works as follows. It takes the partition $\Pi(X)$ of $X$ formed by the non-empty intersections of the maximal clusters (other than $X$) of the input trees. The blocks of $\Pi(X)$ become the maximal clusters of the output. Then it repeats this on each block until the blocks are single taxa. The resulting compatible clusters define the output tree.
- **Aho consensus** (rooted trees) builds its output with the BUILD algorithm of Aho and coauthors from the rooted triples (three-taxon subtrees) displayed by every input tree.

**Proposition.** Loose (semi-strict), Adams and Aho consensus are not monotonic.

## Expansion

Counterexamples on four or five taxa show that Adams, Aho and loose consensus can produce a consensus tree that a later refinement of the inputs contradicts.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Proposition 3.2, <https://doi.org/10.48550/arXiv.2102.04502>.
