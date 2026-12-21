# The triple-covering bound on the number of loci

Let $X$ be a finite set of taxa and
$Y_1, \dots, Y_k$ a pattern of taxon coverage, a family of subsets of $X$, $Y_j$ the taxa with data
for the locus $j$. Call it decisive for all trees if any two binary phylogenetic $X$-trees $T$ and
$T'$ with $T|_{Y_j} = T'|_{Y_j}$ for every $j$ are equal. Here a binary phylogenetic $X$-tree is a
finite tree whose leaves, the vertices of degree $1$, are labelled bijectively by $X$, and whose
other vertices have degree $3$, two such trees being equal when a graph isomorphism maps each leaf
to the leaf with the same label; and for $Y \subseteq X$ with at least two taxa, $T|_Y$ is the
binary phylogenetic $Y$-tree whose splits are the pairs $A \cap Y$, $Y \setminus A$ for the splits
$A$, $X \setminus A$ of $T$ (the two sides of an edge) with both $A \cap Y$ and $Y \setminus A$
nonempty, while $T|_Y = T'|_Y$ for all $T$, $T'$ when $Y$ has fewer than two taxa. Let
$n = |X| \ge 4$ and $n_j = |Y_j|$. If the pattern is decisive for all trees, then

$$\sum_{j=1}^{k} \binom{n_j}{3} \ge \binom{n}{3};$$

if moreover $n_j \le m$ for every $j$, then $k \binom{m}{3} \ge \binom{n}{3}$; and if every $Y_j$
has exactly four taxa, then $4k \ge \binom{n}{3}$.

## Sources

- Sanderson, McMahon and Steel (2010), Methods, "Context 1: Taxon coverage is fixed a priori", Theorem 1, which states the first two for every number of taxa, as $\sum_j n_j(n_j - 1)(n_j - 2) \ge n(n - 1)(n - 2)$ and $k \ge n(n-1)(n-2) / (m(m-1)(m-2))$, with its proof in Appendix: Proofs, which counts the sets of three taxa; and Methods, "Definitions", which states that a family of sets of four taxa decisive for all trees has size at least cubic in $n$. The hypothesis $n \ge 4$, a correction of Theorem 1, the third bound, as the case $m = 4$, and the proof of the triple condition behind the count are derived here.
