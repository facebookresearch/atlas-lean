# Covered quartets of one taxon make taxon coverage decisive

Let $X$ be a finite set of taxa
and $Y_1, \dots, Y_k$ a pattern of taxon coverage, a family of subsets of $X$, $Y_j$ the taxa with
data for the locus $j$. Call it decisive for all trees if any two binary phylogenetic $X$-trees $T$
and $T'$ with $T|_{Y_j} = T'|_{Y_j}$ for every $j$ are equal. Here a binary phylogenetic $X$-tree is
a finite tree whose leaves, the vertices of degree $1$, are labelled bijectively by $X$, and whose
other vertices have degree $3$, two such trees being equal when a graph isomorphism maps each leaf
to the leaf with the same label; and for $Y \subseteq X$ with at least two taxa, $T|_Y$ is the
binary phylogenetic $Y$-tree whose splits are the pairs $A \cap Y$, $Y \setminus A$ for the splits
$A$, $X \setminus A$ of $T$ (the two sides of an edge) with both $A \cap Y$ and $Y \setminus A$
nonempty, while $T|_Y = T'|_Y$ for all $T$, $T'$ when $Y$ has fewer than two taxa. If $X$ has at
least four taxa and $x_0$ is a taxon such that every set of four taxa containing $x_0$ is contained
in some $Y_j$, then the pattern is decisive for all trees.

## Sources

- Sanderson, McMahon and Steel (2010), Methods, "Context 1: Taxon coverage is fixed a priori", which states this sufficient condition, without a citation, when $x_0$ is a reference taxon, one in every $Y_j$; the statement without that assumption, for at least four taxa, and the proof are derived here.
