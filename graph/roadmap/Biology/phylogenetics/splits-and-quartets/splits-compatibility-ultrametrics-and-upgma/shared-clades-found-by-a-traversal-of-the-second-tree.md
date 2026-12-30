# Shared clades found by a traversal of the second tree

Let $T_1,T_2$ be rooted trees on $[n]$ in which every internal vertex has at least two children, given as in the [cost model for comparing trees by traversals](cost-model-for-comparing-trees-by-traversals.md), and let $X$ be the table left by the traversal of $T_1$ that builds its [cluster table](cluster-table-of-a-rooted-tree.md). Run the postorder traversal of $T_2$. At a leaf with label $j$ it reads the number $i$ in row $j$ of the field of numbers and returns $(i,i,1)$. At an internal vertex $v$ it takes, over the triples returned by the children, the smallest first entry $m(v)$, the largest second entry $M(v)$ and the sum $k(v)$ of the third entries, and returns $(m(v),M(v),k(v))$. For every internal vertex $v$ of $T_2$, its clade belongs to $\mathcal N(T_1)$ if and only if $k(v)=M(v)-m(v)+1$ and row $m(v)$ or row $M(v)$ of the field of pairs of $X$ holds $(m(v),M(v))$. Hence counting the internal vertices of $T_2$ that pass this test gives $|\mathcal N(T_1)\cap\mathcal N(T_2)|$. There is a constant $c$, independent of $n$, $T_1$ and $T_2$, such that the traversal with the count costs at most $c\,n$ units.

## Depends on

- [Rooted trees on labelled leaves, their clades and the Robinson–Foulds distance](rooted-trees-on-labelled-leaves-and-their-clades.md)
- [Cost model for comparing trees by traversals](cost-model-for-comparing-trees-by-traversals.md)
- [Cluster table of a rooted tree](cluster-table-of-a-rooted-tree.md)
- [Postorder numbering turns clades into intervals](postorder-leaf-numbering-turns-clades-into-intervals.md)

## Proof depends on

- [Cluster table of a rooted tree](cluster-table-of-a-rooted-tree.md) — the test of a clade of $T_1$ by two rows
- [Postorder numbering turns clades into intervals](postorder-leaf-numbering-turns-clades-into-intervals.md) — $m(v)$, $M(v)$ and $k(v)$ are the smallest number, the largest number and the number of leaves below $v$
- [Clades distinguish vertices in a rooted tree without unary vertices](clades-distinguish-vertices-in-a-rooted-tree-without-unary-vertices.md) — distinct internal vertices of $T_2$ have distinct clades
- [Counting internal vertices of a leaf-labelled tree](counting-internal-vertices-of-a-leaf-labelled-tree.md) — $T_2$ has at most $2n-1$ vertices

## Sources

- S. Briand, C. Dessimoz, N. El-Mabrouk and Y. Nevers, [A linear time solution to the labeled Robinson–Foulds distance problem](https://doi.org/10.1093/sysbio/syac028), Syst. Biol. 71 (2022), 1391–1403, Appendix, Algorithm 3 (findGoodClades), lines 1–22, p. 1402, and the paragraph describing it, p. 1402, for the traversal, the test that the leaves below a vertex form a contiguous run of length $R-L+1$, the lookup in row $L$ or row $R$, and the constant work per vertex.
- W. H. E. Day, [Optimal algorithms for comparing trees with labeled leaves](https://doi.org/10.1007/BF01908061), J. Classification 2 (1985), 7–28 (not read; unverified); the traversal is similar to his COMCLUST, as described by Briand, Dessimoz, El-Mabrouk and Nevers.
