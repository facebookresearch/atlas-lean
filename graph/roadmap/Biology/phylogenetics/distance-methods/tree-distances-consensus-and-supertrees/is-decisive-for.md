# Phylogenetic decisiveness of taxon coverage for a binary tree

Let $X$ be a finite set of
taxa. A binary phylogenetic $X$-tree is a finite tree whose leaves, the vertices of degree $1$, are
labelled bijectively by $X$, and whose other vertices have degree $3$; two such trees are equal when
a graph isomorphism maps each leaf to the leaf with the same label. Removing an edge of a tree
splits its taxa into two sides, a split of the tree. For a set $Y \subseteq X$ of at least two taxa,
the induced subtree $T|_Y$ is the binary phylogenetic $Y$-tree whose splits are the pairs
$A \cap Y$, $Y \setminus A$ for the splits $A$, $X \setminus A$ of $T$ with both $A \cap Y$ and
$Y \setminus A$ nonempty; for a set $Y$ of fewer than two taxa, $T|_Y = T'|_Y$ holds for all trees
$T$ and $T'$. A pattern of taxon coverage is a family $Y_1, \dots, Y_k$ of subsets of $X$, $Y_j$ the
taxa with data for the locus $j$. It is decisive for a binary phylogenetic $X$-tree $T$ if every
binary phylogenetic $X$-tree $T'$ with $T'|_{Y_j} = T|_{Y_j}$ for every $j$ equals $T$.

## Sources

- introduced here, for the decisiveness of a pattern of taxon coverage for a tree of Sanderson, McMahon and Steel (2010), Methods, "Definitions", which is defined there as the induced subtrees $T|_{Y_1}, \dots, T|_{Y_k}$ defining $T$: $X$ is the union of $Y_1, \dots, Y_k$, and $T$ is the only phylogenetic $X$-tree, binary or not, that displays them.
