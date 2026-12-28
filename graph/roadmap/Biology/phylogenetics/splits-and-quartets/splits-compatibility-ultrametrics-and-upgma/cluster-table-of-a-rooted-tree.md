# Cluster table of a rooted tree

Let $T_1$ be a rooted tree on $[n]$ in which every internal vertex has at least two children, given as in the [cost model for comparing trees by traversals](cost-model-for-comparing-trees-by-traversals.md), with an order fixed on the children of each internal vertex. Create a table $X$ and run the postorder traversal of $T_1$. At its $i$th leaf, with label $j$, the traversal writes $i$ into row $j$ of a field of numbers and returns $(i,i)$. At an internal vertex $v$ it takes, over the pairs returned by the children, the smallest first entry $\ell(v)$ and the largest second entry $\rho(v)$, writes the pair $(\ell(v),\rho(v))$ into row $\ell(v)$ and into row $\rho(v)$ of a field of pairs, replacing what those rows held, and returns $(\ell(v),\rho(v))$. After the traversal:

1. for every internal vertex $v$ of $T_1$, row $\ell(v)$ or row $\rho(v)$ of the field of pairs holds $(\ell(v),\rho(v))$;
2. every row of the field of pairs holds $(0,0)$ or $(\ell(w),\rho(w))$ for some internal vertex $w$ of $T_1$.

Consequently, for integers $l,r$ with $1\le l\le r\le n$, the numbers of the leaves of some nontrivial clade of $T_1$ are exactly $l,\ldots,r$ if and only if row $l$ or row $r$ holds $(l,r)$, which is tested with a constant number of operations. There is a constant $c$, independent of $n$ and $T_1$, such that the traversal, with the creation of $X$, costs at most $c\,n$ units.

## Depends on

- [Rooted trees on labelled leaves, their clades and the Robinson–Foulds distance](rooted-trees-on-labelled-leaves-and-their-clades.md)
- [Cost model for comparing trees by traversals](cost-model-for-comparing-trees-by-traversals.md)
- [Postorder numbering turns clades into intervals](postorder-leaf-numbering-turns-clades-into-intervals.md)

## Proof depends on

- [Postorder numbering turns clades into intervals](postorder-leaf-numbering-turns-clades-into-intervals.md) — the numbers written are those of the postorder numbering, and $\ell(v),\rho(v)$ bound the clade of $v$
- [Vertex and clade counts of a rooted tree on labelled leaves](vertex-and-clade-counts-of-a-rooted-tree-on-labelled-leaves.md) — the number of vertices is at most $2n-1$

## Sources

- S. Briand, C. Dessimoz, N. El-Mabrouk and Y. Nevers, [A linear time solution to the labeled Robinson–Foulds distance problem](https://doi.org/10.1093/sysbio/syac028), Syst. Biol. 71 (2022), 1391–1403, Algorithm, p. 1397, for Day's table with $n$ rows, which keeps every clade interval at one of the two rows indexed by its end points, so that a clade is tested in constant time; Appendix, Algorithm 2 (buildX), lines 1–20, p. 1402, for the traversal, and Algorithm Implementation, pp. 1401–1402, for its constant work per vertex.
- W. H. E. Day, [Optimal algorithms for comparing trees with labeled leaves](https://doi.org/10.1007/BF01908061), J. Classification 2 (1985), 7–28 (not read; unverified); the traversal is essentially his BUILD, as described by Briand, Dessimoz, El-Mabrouk and Nevers.
