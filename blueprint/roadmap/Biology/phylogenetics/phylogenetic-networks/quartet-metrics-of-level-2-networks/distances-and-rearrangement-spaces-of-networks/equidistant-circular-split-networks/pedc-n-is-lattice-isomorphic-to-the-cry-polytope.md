# PEDC_n is lattice-isomorphic to the CRY polytope

This page compares a bounded cross-section of the equidistant cone of the complete circular split system with the Chan–Robbins–Yuen polytope from geometric combinatorics. It answers how the two polytopes are related as lattice polytopes.

**Setting.** Leaves $1, \dots, n$ and a root $0$ are placed in circular order $0, 1, \dots, n$. A *split* is a bipartition $A|B$ of $\{0, \dots, n\}$. It is *circular* if both parts are intervals of the circular order, and it *separates* $i$ and $j$ if $i$ and $j$ lie in different parts. A *rooted circular split system* $N$ with nonnegative weights $\mathbf{a} = (a_{A|B})$ defines the distance $\delta_{N,\mathbf{a}}(i,j) = \sum_{A|B \in N \text{ separating } i, j} a_{A|B}$. The network is *equidistant* if $\delta_{N,\mathbf a}(0, i)$ is the same for all leaves $i$. The *complete circular split system* $KN_n$ consists of all $\binom{n+1}{2} - 1$ circular splits (all diagonals of the $(n+1)$-gon plus the $n$ leaf splits). The *equidistant cone* of $N$ is

$$EDC_N = \{\delta_{N,\mathbf a} : \mathbf a \ge 0,\ (N, \delta_{N,\mathbf a}) \text{ equidistant}\} \subseteq \mathbb{R}^{\binom n2},$$

recorded on leaf pairs. So a point $\delta$ has one coordinate $\delta(i,j)$ for each pair of leaves $1 \le i < j \le n$. The *Chan–Robbins–Yuen polytope* $CRY_n$ is the set of real $n \times n$ matrices $x$ with $x_{ij} \ge 0$ for all $i, j$, every row sum and every column sum equal to $1$, and $x_{ij} = 0$ whenever $i - j > 1$. The *Ehrhart series* of a polytope $P$ with respect to a lattice $L$ is $\sum_{t \ge 0} |tP \cap L|\, z^t$. Its *normalized volume* is its volume measured in units of the smallest simplex of $L$.

**Theorem.** The polytope $PEDC_n = EDC_{KN_n} \cap \{\delta : \delta(1,n) \le 1\}$ is affinely isomorphic, preserving the vertex lattice, to the Chan–Robbins–Yuen polytope $CRY_n$ (a face of the Birkhoff polytope); hence the two have the same Ehrhart series and normalized volume.

## Expansion

Matching the cross-section to the Chan–Robbins–Yuen flow polytope transfers its known volume formula, $\mathrm{Vol}(CRY_n) = \prod_{i=1}^{n-2} \mathrm{Cat}(i)$ with $\mathrm{Cat}(i) = \frac{1}{i+1}\binom{2i}{i}$, a product of Catalan numbers, to these phylogenetic network spaces.

## Sources

- Bryson Kagy and Seth Sullivant, "Equidistant Circular Split Networks", SIAM Journal on Applied Algebra and Geometry 9 (2025), 1–32, <https://doi.org/10.1137/24m1642263>; numbering as in arXiv:2402.11032: Theorem 6.2.
