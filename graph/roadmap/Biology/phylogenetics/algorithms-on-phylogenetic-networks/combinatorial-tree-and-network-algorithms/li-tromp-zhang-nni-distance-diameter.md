# Li-Tromp-Zhang bounds on the nearest neighbour interchange distance

The nearest neighbour interchange distance between two unrooted binary trees with n leaves is at most of order n log n, and this order is attained, so the NNI graph has diameter of order n log n.

For $n\ge4$ let $\mathcal T_n$ be the set of unrooted binary trees with leaf set $[n]$, and let $d_{\mathrm{NNI}}(T,T')$ be the least number of nearest neighbour interchanges (swaps of two subtrees across an internal edge) transforming $T$ into $T'$.

**Theorem (Li–Tromp–Zhang, 1996).** Under the hypotheses above, there are constants $c,C>0$ such that for all $n\ge4$

$$
c\,n\log n\ \le\ \max_{T,T'\in\mathcal T_n}d_{\mathrm{NNI}}(T,T')\ \le\ n\log_2 n+C\,n .
$$

The upper bound transforms both trees into a common caterpillar through balanced intermediate trees; the lower bound follows by comparing $\lvert\mathcal T_n\rvert=(2n-5)!!$ with the number of trees within a given NNI distance.

## Depends on

None.

## Proof depends on

- [The number of unrooted binary phylogenetic trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/nat-card-unrooted-binary-tree.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. NNI moves on unrooted binary trees and the NNI graph.
2. Upper bound via transforming into a caterpillar/balanced tree with n log n moves.
3. Lower bound by counting trees within distance d and corrections.

## Sources

- [M. Li, J. Tromp and L. Zhang, *On the Nearest Neighbour Interchange Distance Between Evolutionary Trees*, Journal of Theoretical Biology (1996)](https://doi.org/10.1006/jtbi.1996.0188)
