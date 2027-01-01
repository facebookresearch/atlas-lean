# Day's linear-time Robinson–Foulds algorithm

Let $T_1,T_2$ be rooted trees on $[n]$ in which every internal vertex has at least two children, given as in the [cost model for comparing trees by traversals](cost-model-for-comparing-trees-by-traversals.md). Run the traversal of $T_1$ that builds its cluster table, counting the internal vertices $i_1$ of $T_1$. Then run the traversal of $T_2$ that tests its clades against that table, counting the internal vertices $i_2$ of $T_2$ and the number $s$ of those whose clade belongs to $\mathcal N(T_1)$. Output $i_1+i_2-2s$.

The output equals $d_{\mathrm{RF}}(T_1,T_2)$, and there is a constant $C$, independent of $n$, $T_1$ and $T_2$, such that the run costs at most $C\,n$ units.

For $n\ge3$, let $T,T'$ be unrooted trees whose leaves are labelled by $[n]$ and whose other vertices all have degree at least $3$, given as in the same cost model, and let $T^1,T'^1$ be the rooted trees obtained by directing their edges away from the neighbor of the leaf labelled $1$, as in [Rooting two unrooted trees at a common leaf](rooting-two-unrooted-trees-at-a-common-leaf.md). Run the two traversals above on $T$ and $T'$ themselves, starting each at the neighbor of the leaf labelled $1$, a vertex reached from a vertex $u$ having as children its neighbors other than $u$, so that they visit $T^1$ and $T'^1$. The output is the number of nontrivial splits that belong to exactly one of $T$ and $T'$, and the whole run costs at most $C\,n$ units, for a constant $C$ independent of $n$, $T$ and $T'$.

## Depends on

- [Rooted trees on labelled leaves, their clades and the Robinson–Foulds distance](rooted-trees-on-labelled-leaves-and-their-clades.md)
- [Cost model for comparing trees by traversals](cost-model-for-comparing-trees-by-traversals.md)
- [Rooting two unrooted trees at a common leaf](rooting-two-unrooted-trees-at-a-common-leaf.md)
- [Cluster table of a rooted tree](cluster-table-of-a-rooted-tree.md)
- [Shared clades found by a traversal of the second tree](shared-clades-found-by-a-traversal-of-the-second-tree.md)

## Proof depends on

- [Cluster table of a rooted tree](cluster-table-of-a-rooted-tree.md)
- [Shared clades found by a traversal of the second tree](shared-clades-found-by-a-traversal-of-the-second-tree.md)
- [Clades distinguish vertices in a rooted tree without unary vertices](clades-distinguish-vertices-in-a-rooted-tree-without-unary-vertices.md) — $\mathcal N(T_j)$ has $i_j$ members
- [Counting internal vertices of a leaf-labelled tree](counting-internal-vertices-of-a-leaf-labelled-tree.md) — each tree has at most $2n-1$ vertices

## Sources

- S. Briand, C. Dessimoz, N. El-Mabrouk and Y. Nevers, [A linear time solution to the labeled Robinson–Foulds distance problem](https://doi.org/10.1093/sysbio/syac028), Syst. Biol. 71 (2022), 1391–1403, Algorithm, pp. 1396–1397, for the reduction to rooted trees and for Day's data structure and his $O(n)$ algorithm for the Robinson–Foulds distance; Appendix, Algorithm Implementation, pp. 1401–1402, for the two traversals (Algorithm 2, essentially Day's BUILD, and Algorithm 3, similar to Day's COMCLUST) with constant work per vertex, and Theorem 2, p. 1403, for the linear bound of their labelled variant.
- Original result: W. H. E. Day, [Optimal algorithms for comparing trees with labeled leaves](https://doi.org/10.1007/BF01908061), J. Classification 2 (1985), 7–28 (not read; unverified). The algorithm here follows Briand, Dessimoz, El-Mabrouk and Nevers.

## Related topics

- [Robinson–Foulds distance](rf-dist.md) — the distance for unrooted binary trees
