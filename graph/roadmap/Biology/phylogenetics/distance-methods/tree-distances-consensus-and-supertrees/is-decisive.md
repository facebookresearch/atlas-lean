# Phylogenetic decisiveness of taxon coverage for all trees

Let $X$ be a finite set of taxa.
A binary phylogenetic $X$-tree is a finite tree whose leaves, the vertices of degree $1$, are
labelled bijectively by $X$, and whose other vertices have degree $3$; two such trees are equal when
a graph isomorphism maps each leaf to the leaf with the same label. Removing an edge of a tree
splits its taxa into two sides, a split of the tree. For a set $Y \subseteq X$ of at least two taxa,
the induced subtree $T|_Y$ is the binary phylogenetic $Y$-tree whose splits are the pairs
$A \cap Y$, $Y \setminus A$ for the splits $A$, $X \setminus A$ of $T$ with both $A \cap Y$ and
$Y \setminus A$ nonempty; for a set $Y$ of fewer than two taxa, $T|_Y = T'|_Y$ holds for all trees
$T$ and $T'$. A pattern of taxon coverage is a family $Y_1, \dots, Y_k$ of subsets of $X$, $Y_j$ the
taxa with data for the locus $j$. It is decisive for all trees if any two binary phylogenetic
$X$-trees $T$ and $T'$ with $T|_{Y_j} = T'|_{Y_j}$ for every $j$ are equal.

## Sources

- introduced here, for phylogenetic decisiveness for all trees of Sanderson, McMahon and Steel (2010), Methods, "Definitions", which is defined there in these words, with $T|_Y$ the tree obtained from the minimal subtree of $T$ connecting $Y$ by suppressing its vertices of degree two.
