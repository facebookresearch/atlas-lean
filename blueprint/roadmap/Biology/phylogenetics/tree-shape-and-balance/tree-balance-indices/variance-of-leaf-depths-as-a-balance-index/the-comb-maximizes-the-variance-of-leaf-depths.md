# The comb maximizes the variance of leaf depths

This page identifies the rooted trees with $n$ leaves on which the variance of the leaves' depths, a balance index going back to Sackin, takes its largest value. It also gives that largest value in closed form.

**Definitions.** Rooted trees here have no out-degree-1 nodes (every internal node has at least two children); without this restriction the extremal statements fail, since a root with one leaf child and one unary child above a leaf gives depths $1, 2$ and $V = 1/4$, whereas the two-leaf comb has $V = 0$. For such a rooted tree $T$ with leaf set $L(T)$, $|L(T)| = n$, let $\delta_T(x)$ be the depth of leaf $x$ (number of edges from the root), $S(T) = \sum_x\delta_T(x)$ the Sackin index and $S^{(2)}(T) = \sum_x\delta_T(x)^2$. The **variance of the leaves' depths** is

$$V(T) = \frac1n S^{(2)}(T) - \frac{1}{n^2}S(T)^2.$$

A tree is **bifurcating** when every internal node has exactly two children. Trees that need not be bifurcating are called multifurcating. The comb $K_n$ (caterpillar) is the bifurcating tree with $n$ leaves in which every internal node has a leaf child. It has depths $1,2,\dots,n-1,n-1$.

**Theorem.** Over all rooted trees with $n$ leaves (multifurcations allowed), the maximum of $V$ is attained exactly at the comb, with

$$V(K_n) = \frac{(n-1)(n-2)(n^2 + 3n - 6)}{12n^2};$$

the comb is bifurcating, so this is also the maximum among bifurcating trees.

## Expansion

The comb result is proved by induction on $n$, tracking how $V$ changes when a deepest leaf is removed. So $V$ agrees with Sackin, Colless and cophenetic indices on the most imbalanced tree.

## Sources

- T. M. Coronado, A. Mir, F. Rosselló, L. Rotger, "On Sackin's original proposal: the variance of the leaves' depths as a phylogenetic balance index", BMC Bioinformatics 21 (2020) 154, Theorem 1 and the formula for $V(K_n)$ stated after it (Results), <https://doi.org/10.1186/s12859-020-3405-1>, PMCID PMC7181513.
