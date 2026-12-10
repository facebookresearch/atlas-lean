# Loose, Adams and Aho monotone on linear profiles

This page looks at loose, Adams and Aho consensus on a restricted class of refinements. In these refinements, both the original profile and the refined profile are chains of trees, and each tree in a chain refines the one before it. The page asks whether these methods then respect refinement.

**Definitions.** A consensus method $\phi$ maps a profile $\mathcal P=(T_1,\dots,T_k)$ of phylogenetic $X$-trees (all rooted or all unrooted, all on the same taxon set $X$) to a single $X$-tree. A cluster of a rooted tree is the set of leaves of one of its pendant subtrees. A split $A|B$ of an unrooted tree is the bipartition of $X$ into two non-empty parts that you get by deleting one of its edges. Write $T\preceq T'$ ($T'$ refines $T$) if every cluster (rooted case) or split (unrooted case) of $T$ is a cluster/split of $T'$. Two clusters $c_1,c_2$ are compatible if $c_1\subseteq c_2$, $c_2\subseteq c_1$ or $c_1\cap c_2=\emptyset$. Two splits $A|B$ and $\tilde A|\tilde B$ are compatible if at least one of $A\cap\tilde A$, $A\cap\tilde B$, $B\cap\tilde A$, $B\cap\tilde B$ is empty. A cluster (split) is compatible with a tree if it is compatible with every cluster (split) of that tree.

- A profile is **linearly ordered by $\preceq$** if its trees can be listed so that each tree refines the one before it.
- For profiles $\mathcal P=(T_1,\dots,T_k)$ and $\mathcal P'=(T_1',\dots,T_k')$ with $T_i\preceq T_i'$ for all $i$, the profile $\mathcal P'$ is the **refined profile** and $\mathcal P$ is the **original profile**.
- The **loose (semi-strict) consensus** tree $\mathtt{loose}(\mathcal P)$ has exactly the clusters (splits) that are present in at least one tree of $\mathcal P$ and compatible with every tree of $\mathcal P$.
- **Adams consensus** (rooted trees) works as follows. It takes the partition $\Pi(X)$ of $X$ formed by the non-empty intersections of the maximal clusters (other than $X$) of the input trees. The blocks of $\Pi(X)$ become the maximal clusters of the output. Then it repeats this on each block until the blocks are single taxa. The resulting compatible clusters define the output tree.
- **Aho consensus** (rooted trees) builds its output with the BUILD algorithm of Aho and coauthors from the rooted triples (three-taxon subtrees) displayed by every input tree.

**Proposition.** Loose (semi-strict), Adams and Aho consensus become monotone on refined profiles that are linearly ordered by $\preceq$, when the original profile is also linearly ordered by $\preceq$. That is, let $\phi$ be one of these three methods, and let $\mathcal P=(T_1,\dots,T_k)$ and $\mathcal P'=(T_1',\dots,T_k')$ be profiles with $T_i\preceq T_i'$ for all $i$, both linearly ordered by $\preceq$. Then $\phi(\mathcal P)\preceq\phi(\mathcal P')$.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Proposition 3.3, <https://doi.org/10.48550/arXiv.2102.04502>.
