# John–Sachs determinant theorem for Kekulé counts of benzenoids

The number of Kekulé structures of a benzenoid system drawn with vertical edges is the determinant of the matrix that counts monotone downward paths from its peaks to its valleys; it is zero when peaks and valleys are unequal in number.

Use benzenoid systems $B$ drawn in the hexagonal lattice with vertical edges, their Kekulé structures, $K(B)$, peaks, valleys and monotone paths as in [Benzenoid system and Kekulé structures](benzenoid-system-and-kekule-structures.md). Let $P_1,\dots,P_p$ be the peaks and $V_1,\dots,V_v$ the valleys of $B$, each listed from left to right, that is in increasing $x$-coordinate.

**Theorem.** If $p\ne v$ then $K(B)=0$. If $p=v=k$, let $W$ be the $k\times k$ matrix whose entry $W_{ij}$ is the number of monotone paths in $B$ from $P_i$ to $V_j$. Then

$$K(B)=\det W .$$

For any other orderings of the peaks and of the valleys the rows and columns of $W$ are permuted, and $K(B)=\lvert\det W\rvert$ still holds.

Moreover the Kekulé structures of $B$ are in bijection with the families of $k$ pairwise vertex-disjoint monotone paths joining the $k$ peaks to the $k$ valleys. For benzene ($k=1$, two monotone paths) the formula gives $K=2$.

## Context

Research-level mathematical chemistry, standard in the Kekulé-structure literature since the work of John and Sachs. The determinant has size equal to the number of peaks, typically far smaller than the number of vertices, which makes it the method of choice for hand and machine counts of Kekulé structures of large benzenoid hydrocarbons. Every benzenoid system has at least one peak (a highest vertex) and at least one valley.

## Depends on

- [Benzenoid system and Kekulé structures](benzenoid-system-and-kekule-structures.md)

## Proof depends on

- [Lindström–Gessel–Viennot lemma](../../../Combinatorics/catalan-numbers-lattice-paths/dyck-paths-lattice-walks/lindstrom-gessel-viennot.md)

## Proof sketch

Colour the lattice properly black and white so that peaks are black (a peak has its two neighbours below it, so all peaks lie in one colour class) and valleys are white. Counting vertical edges row by row gives $n_{\mathrm b}-n_{\mathrm w}=p-v$, and a perfect matching of a bipartite graph needs $n_{\mathrm b}=n_{\mathrm w}$, which proves the case $p\ne v$. For a perfect matching $M$, start at each peak and walk downward along the unique matched slanted edge, then the unmatched vertical edge below, and so on; the walk alternates matched slanted edges and unmatched vertical edges and stops at a valley. These $k$ walks are vertex-disjoint monotone paths, and conversely the matching is recovered by taking every slanted edge on the paths and every vertical edge off them, giving the bijection. The Lindström–Gessel–Viennot lemma, applied to the acyclic network of downward edges with the $y$-coordinate as rank, expresses the signed count of vertex-disjoint path families as $\det W$; planarity of $B$ and the left-to-right order of peaks and valleys force every contributing permutation to have the same sign, and with the left-to-right orderings that common sign is $+1$, so $\det W$ equals the number of families.

## Sources

- Peter John and Horst Sachs, *Calculating the numbers of perfect matchings and of spanning trees, Pauling's orders, the characteristic polynomial, and the eigenvectors of a benzenoid system*, in *Advances in the Theory of Benzenoid Hydrocarbons*, Topics in Current Chemistry, vol. 153, Springer, 1990, pp. 145–179. <https://doi.org/10.1007/3-540-51505-4_22>
- S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in Chemistry, vol. 46, Springer, 1988, Ch. 14 (*Determinant Formulas*, pp. 245–272). <https://doi.org/10.1007/978-3-662-00892-8>
