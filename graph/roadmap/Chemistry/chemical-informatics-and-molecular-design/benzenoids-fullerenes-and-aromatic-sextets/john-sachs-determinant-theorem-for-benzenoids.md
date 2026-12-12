# John–Sachs determinant theorem for Kekulé counts of benzenoids

The number of Kekulé structures of a benzenoid system drawn with vertical edges is the determinant of the matrix that counts monotone downward paths from its peaks to its valleys; it is zero when peaks and valleys are unequal in number.

Fix the regular hexagonal lattice in $\mathbb R^2$ drawn so that one third of its edges are vertical. A *benzenoid system* $B$ is the finite plane graph formed by the vertices and edges of the lattice lying on or inside a cycle $C$ of the lattice; $C$ is the perimeter and the hexagons inside $C$ are the hexagons of $B$ (at least one). A *Kekulé structure* of $B$ is a perfect matching, and $K(B)$ is their number. A vertex of $B$ is a *peak* if its $y$-coordinate exceeds that of each of its neighbours in $B$, and a *valley* if it is below each of them; peaks and valleys lie on $C$ and have degree $2$. A *monotone path* is a path in $B$ along which the $y$-coordinate strictly decreases at every step (each step uses a vertical or a slanted edge downward). Let $P_1,\dots,P_p$ be the peaks and $V_1,\dots,V_v$ the valleys, each listed from left to right, that is in increasing $x$-coordinate.

**Theorem.** If $p\ne v$ then $K(B)=0$. If $p=v=k$, let $W$ be the $k\times k$ matrix whose entry $W_{ij}$ is the number of monotone paths in $B$ from $P_i$ to $V_j$. Then

$$K(B)=\det W .$$

For any other orderings of the peaks and of the valleys the rows and columns of $W$ are permuted, and $K(B)=\lvert\det W\rvert$ still holds.

Moreover the Kekulé structures of $B$ are in bijection with the families of $k$ pairwise vertex-disjoint monotone paths joining the $k$ peaks to the $k$ valleys. For benzene ($k=1$, two monotone paths) the formula gives $K=2$.

## Context

Research-level mathematical chemistry, standard in the Kekulé-structure literature since the work of John and Sachs. The determinant has size equal to the number of peaks, typically far smaller than the number of vertices, which makes it the method of choice for hand and machine counts of Kekulé structures of large benzenoid hydrocarbons. Every benzenoid system has at least one peak (a highest vertex) and at least one valley.

## Depends on

None.

## Proof depends on

None.

## Expansion

Colour the lattice properly black and white so that peaks are black (a peak has its two neighbours below it, so all peaks lie in one colour class) and valleys are white. Counting vertical edges row by row gives $n_{\mathrm b}-n_{\mathrm w}=p-v$, and a perfect matching of a bipartite graph needs $n_{\mathrm b}=n_{\mathrm w}$, which proves the case $p\ne v$. For a perfect matching $M$, start at each peak and walk downward along the unique matched slanted edge, then the unmatched vertical edge below, and so on; the walk alternates matched slanted edges and unmatched vertical edges and stops at a valley. These $k$ walks are vertex-disjoint monotone paths, and conversely the matching is recovered by taking every slanted edge on the paths and every vertical edge off them, giving the bijection. The Lindström–Gessel–Viennot lemma expresses the signed count of vertex-disjoint path families as $\det W$; planarity of $B$ and the left-to-right order of peaks and valleys force every contributing permutation to have the same sign, and with the left-to-right orderings that common sign is $+1$, so $\det W$ equals the number of families. Missing prerequisites on the graph: the hexagonal lattice with its embedding and the definition of benzenoid systems, peaks and valleys, monotone paths, and the Lindström–Gessel–Viennot lemma for acyclic planar networks.

## Sources

- S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in Chemistry, Springer, 1988. <https://doi.org/10.1007/978-3-662-00892-8>
- Peter John and Horst Sachs, *Calculating the numbers of perfect matchings and of spanning trees, Pauling's orders, the characteristic polynomial, and the eigenvectors of a benzenoid system*, Topics in Current Chemistry (1990), 145–179. <https://doi.org/10.1007/3-540-51505-4_22>
