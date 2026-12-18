# Weighted-cover threshold for a nontrivial BHV refinement

Let $T,T'$ be BHV trees on the same finite leaf set, with disjoint sets $E,E'$ of positive-length interior-edge splits, respectively. Take nonempty subsets $A\subseteq E$ and $B\subseteq E'$, and let $G(A,B)$ be their incompatibility graph. For each $g\in A\cup B$, let $\ell(g)>0$ be the length of the interior edge represented by $g$ in $T$ if $g\in A$ and in $T'$ if $g\in B$. For $S\subseteq A\cup B$, write $\lVert S\rVert=(\sum_{g\in S}\ell(g)^2)^{1/2}$. Give each vertex $e\in A$ weight $\ell(e)^2/\lVert A\rVert^2$ and each vertex $f\in B$ weight $\ell(f)^2/\lVert B\rVert^2$. Two splits are compatible if at least one of the four intersections between a side of the first split and a side of the second is empty. Let $A=C_1\sqcup C_2$ and $B=D_1\sqcup D_2$ be partitions with all four blocks nonempty. Then $C_1\cup D_2$ is a vertex cover of total weight less than $1$ if and only if every split in $C_2$ is compatible with every split in $D_1$ and $\lVert C_1\rVert/\lVert D_1\rVert<\lVert C_2\rVert/\lVert D_2\rVert$. A vertex cover contains at least one endpoint of every graph edge, and its total weight is the sum of its vertex weights.

## Depends on

- [Incompatibility graph of two BHV edge sets](bhv-incompatibility-graph.md)
- [Tree Space](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space.md)

## Proof depends on

None.

## Sources

- M. Owen and J. S. Provan, A Fast Algorithm for Computing Geodesic Distances in Tree Space, IEEE/ACM Transactions on Computational Biology and Bioinformatics 8 (2011), 2–13, arXiv:0907.3942v2, Section 3, the normalization and vertex-cover argument between Lemmas 3.2 and 3.3.
