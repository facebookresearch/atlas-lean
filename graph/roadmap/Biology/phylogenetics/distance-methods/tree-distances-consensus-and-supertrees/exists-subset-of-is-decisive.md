# Decisive taxon coverage covers every triple of taxa

Let $X$ be a finite set of taxa and
$Y_1, \dots, Y_k$ a pattern of taxon coverage, a family of subsets of $X$, $Y_j$ the taxa with data
for the locus $j$. Call it decisive for all trees if any two binary phylogenetic $X$-trees $T$ and
$T'$ with $T|_{Y_j} = T'|_{Y_j}$ for every $j$ are equal. Here a binary phylogenetic $X$-tree is a
finite tree whose leaves, the vertices of degree $1$, are labelled bijectively by $X$, and whose
other vertices have degree $3$, two such trees being equal when a graph isomorphism maps each leaf
to the leaf with the same label; and for $Y \subseteq X$ with at least two taxa, $T|_Y$ is the
binary phylogenetic $Y$-tree whose splits are the pairs $A \cap Y$, $Y \setminus A$ for the splits
$A$, $X \setminus A$ of $T$ (the two sides of an edge) with both $A \cap Y$ and $Y \setminus A$
nonempty, while $T|_Y = T'|_Y$ for all $T$, $T'$ when $Y$ has fewer than two taxa. If $X$ has at
least four taxa and the pattern is decisive for all trees, then every set of three taxa is contained
in some $Y_j$.

## Sources

- Sanderson, McMahon and Steel (2010), Methods, "Context 1: Taxon coverage is fixed a priori", and Appendix, proof of Theorem 1, which state it for every number of taxa, citing Humphries (2008), Lemma 6.2.1 (not read); the hypothesis that $X$ has at least four taxa corrects it, and the proof, from the four-block condition, is derived here.
