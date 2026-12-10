# Adams and Aho consensus not non-contradictory

This page asks whether Adams consensus or Aho consensus can return a tree with a cluster that is incompatible with every input tree.

**Definitions.** A consensus method $\phi$ maps a profile $\mathcal P=(T_1,\dots,T_k)$ of rooted phylogenetic $X$-trees to a single rooted $X$-tree. A cluster of a rooted tree is the set of leaves of one of its pendant subtrees. Two clusters $c_1,c_2$ are compatible if $c_1\subseteq c_2$, $c_2\subseteq c_1$ or $c_1\cap c_2=\emptyset$. A cluster is compatible with a tree if it is compatible with every cluster of that tree.

- $\phi$ is **non-contradictory** if every cluster of $\phi(\mathcal P)$ is compatible with at least one input tree.
- **Adams consensus** works as follows. It takes the partition $\Pi(X)$ of $X$ formed by the non-empty intersections of the maximal clusters (other than $X$) of the input trees. The blocks of $\Pi(X)$ become the maximal clusters of the output. Then it repeats this on each block until the blocks are single taxa. The resulting compatible clusters define the output tree.
- **Aho consensus** builds its output with the BUILD algorithm of Aho and coauthors from the rooted triples (three-taxon subtrees) displayed by every input tree.

**Proposition.** Adams and Aho consensus are not non-contradictory.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Proposition 3.4, <https://doi.org/10.48550/arXiv.2102.04502>.
