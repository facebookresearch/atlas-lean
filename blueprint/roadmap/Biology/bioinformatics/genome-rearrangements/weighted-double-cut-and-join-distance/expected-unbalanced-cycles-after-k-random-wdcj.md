# Expected unbalanced cycles after k random wDCJ

This page is about genomes that evolve by random weighted double cut and join (wDCJ) operations. It asks how many unbalanced cycles the breakpoint graph of the start genome and the evolved genome is expected to contain after $k$ random operations. This number is the parameter of the exact wDCJ distance algorithms.

A *genome* on a set of $2n$ extremities is a perfect matching on these extremities, that is, a set of $n$ disjoint edges. The genome is *weighted* when each edge $e$ has a nonnegative weight $w(e)$. A DCJ deletes two edges $ab$ and $cd$ and adds either the edges $ac$ and $bd$ or the edges $ad$ and $bc$.

A *random wDCJ* is one step of the following Markov chain on weighted genomes. The step picks two edges $ab$, $cd$ uniformly at random and reconnects them by a DCJ, with each of the two reconnections chosen with probability $1/2$. It draws $x$ uniformly in $[0, w(ab)]$ and $y$ uniformly in $[0, w(cd)]$. Then it assigns weight $x + y$ to one new edge and $w(ab) + w(cd) - x - y$ to the other, each with probability $1/2$.

For two weighted genomes $g_1$ and $g_2$ on the same extremities, the *breakpoint graph* $BG(g_1, g_2)$ is their union. It is a set of disjoint cycles whose edges belong alternately to $g_1$ and $g_2$. The *imbalance* $I(C)$ of a cycle $C$ is the total weight of its $g_1$-edges minus the total weight of its $g_2$-edges. A cycle is *unbalanced* when $I(C) \ne 0$. The number of unbalanced cycles in $BG(g_1, g_2)$ is $n_u$, and $E(n_u)$ is its expected value over the random wDCJ. The bound $O(\cdot)$ holds as $n$ and $k$ grow.

**Theorem.** If $k$ random wDCJ are applied to a weighted genome $g_1$ with $n$ edges to produce $g_2$, the expected number of unbalanced cycles in $BG(g_1, g_2)$ satisfies
$$E(n_u) = O\!\left(\frac{k}{\sqrt n}\right).$$

The wDCJ distance is the minimum number of wDCJ that transform $g_1$ into $g_2$. Since the exact wDCJ distance can be computed in $O^*(3^{n_u})$ time, this bound explains why the exact algorithms remain fast on genomes that evolved by moderately many rearrangements. Here $O^*$ hides factors polynomial in $n$.

## Depends on

- [wDCJ distance formula and its complexity](wdcj-distance-formula-and-its-complexity.md)

## Proof depends on

- [wDCJ distance formula and its complexity](wdcj-distance-formula-and-its-complexity.md)

## Expansion

Split unbalanced cycles by size at threshold $s = \sqrt n$. Here the size of a cycle is half the number of its edges. Each large unbalanced cycle forces at least $s$ operations by the distance formula, so there are at most $k/\sqrt n$ of them. A small cycle arises from a split that produces a cycle of size below $s$, which has probability $O(s/n)$ per step among the $O(n^2)$ possible operations, giving an expected $O(ks/n) = O(k/\sqrt n)$ small unbalanced cycles.

## Sources

- G. Fertin, G. Jean and E. Tannier, "Algorithms for computing the double cut and join distance on both gene order and intergenic sizes", *Algorithms for Molecular Biology* 12 (2017), section "A probabilistic model of evolution by wDCJ", Theorem 14. <https://doi.org/10.1186/s13015-017-0107-y> (PMC5460591)
