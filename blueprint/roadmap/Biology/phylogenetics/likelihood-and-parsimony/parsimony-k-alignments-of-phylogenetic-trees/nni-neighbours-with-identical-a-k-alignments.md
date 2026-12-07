# NNI neighbours with identical A_k-alignments

This page considers two unrooted binary phylogenetic trees that differ by one nearest-neighbour interchange around an inner edge. It asks when the two trees have the same set of binary characters with parsimony score $k$, in terms of the sizes of the four subtrees around that edge.

**Definitions.** Let $X$ be a finite taxon set with $|X| = n$. Let $T$ be an unrooted binary phylogenetic $X$-tree, that is, a tree with no vertex of degree 2 and with maximum degree 3, whose leaves are bijectively labelled by $X$. A *binary character* is a map $f: X \to \{a,b\}$. An *extension* of $f$ on $T$ is a map $g$ from the vertices of $T$ to $\{a,b\}$ that agrees with $f$ on $X$. Its *changing number* is the number of edges $\{v,w\}$ of $T$ with $g(v) \ne g(w)$. The Fitch parsimony score $l(f,T)$ of $f$ on $T$ is the minimum changing number over all extensions of $f$ on $T$. For an integer $k \ge 1$ the *$A_k$-alignment* of $T$ is

$$A_k(T) = \{ f : X \to \{a,b\} \ :\ l(f,T) = k \}.$$

An *inner edge* of $T$ is an edge that is not incident to a leaf. Removing an inner edge splits the leaves into two sets $A$ and $B$, and we write the edge as $A|B$. Each side is then a rooted subtree whose root has two maximal pending subtrees. For a real number $x$, $\lfloor x \rfloor$ is the largest integer that is at most $x$.

**Proposition.** Let $T$ have an inner edge $A|B$ separating pending subtrees with leaf sets $A_1, A_2$ (on the $A$ side) and $B_1, B_2$ (on the $B$ side), of sizes $n_1,\ldots,n_4$, and let $\widetilde T$ be obtained by exchanging the subtrees on $A_2$ and $B_2$ (a nearest-neighbour interchange). With $s(T,\widetilde T) = \sum_{i=1}^4 \lfloor (n_i-1)/2\rfloor$,

$$A_k(T) = A_k(\widetilde T) \iff s(T,\widetilde T) < k-2 .$$

## Expansion

The criterion counts how many edge-disjoint leaf-to-leaf paths can be packed inside the four pending subtrees. If fewer than $k-2$ fit there, every score-$k$ character must use the central edge structure in the same way on both trees, so the alignments coincide.

## Sources

- Mirko Wilde and Mareike Fischer, "A Complete Characterization of Pairs of Binary Phylogenetic Trees with Identical $A_k$-Alignments", Annals of Combinatorics (2026), <https://doi.org/10.1007/s00026-026-00848-4>; arXiv:2408.07011, Proposition 3.
