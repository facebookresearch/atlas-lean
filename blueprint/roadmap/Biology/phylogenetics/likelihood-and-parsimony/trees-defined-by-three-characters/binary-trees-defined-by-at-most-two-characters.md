# Binary trees defined by at most two characters

Which binary phylogenetic trees can be pinned down, up to isomorphism, by a set of at most two multistate characters? This page answers that question with a forbidden internal subtree, the 3-star, and with the shape of the tree.

**Setting.** A *phylogenetic $X$-tree* is an unrooted tree with leaf set $X$ and no vertices of degree two. It is *binary* if every internal (non-leaf) vertex has degree three. A *character* on a set $X$ of taxa is a partition of $X$ (its parts are character states; the number of states is unbounded). A set $\mathcal C$ of characters is *convex* on a phylogenetic $X$-tree $T$ if, for every $\chi \in \mathcal C$, the minimal subtrees of $T$ spanning the different parts of $\chi$ are pairwise vertex-disjoint (each state arises once, with no parallel or reverse changes). $\mathcal C$ *defines* $T$ if it is convex on $T$ and on no other phylogenetic $X$-tree up to isomorphism (a graph isomorphism that is the identity on $X$). $T$ is *defined by a set of at most two characters* if some such $\mathcal C$ with at most two members defines $T$.

An *internal edge* of $T$ is a non-pendant edge, and an *internal subtree* of $T$ is a subtree all of whose edges are internal. The **3-star** is the tree with one center and three leaves. A *caterpillar* is a binary phylogenetic tree in which every internal vertex is adjacent to a leaf.

**Theorem.** Let $T$ be a binary phylogenetic tree. Then $T$ is defined by a set of at most two characters if and only if $T$ has no internal subtree isomorphic to the 3-star, i.e. if and only if $T$ is a caterpillar.

## Expansion

A vertex incident with three internal edges cannot be resolved by two characters, since each internal edge must be "crossed" by some character and only two characters are available to separate three directions; caterpillars are defined by pairing consecutive cherries in two staggered ways.

## Sources

- Katharina T. Huber, Simone Linz, Vincent Moulton and Charles Semple, "Phylogenetic Trees Defined by at Most Three Characters", The Electronic Journal of Combinatorics 31 (2024), P4.42, <https://doi.org/10.37236/12560>; numbering as in arXiv:2311.09340: Section 1, Theorem 1.2; Section 2, caterpillar theorem (defined by at most two characters if and only if a caterpillar).
