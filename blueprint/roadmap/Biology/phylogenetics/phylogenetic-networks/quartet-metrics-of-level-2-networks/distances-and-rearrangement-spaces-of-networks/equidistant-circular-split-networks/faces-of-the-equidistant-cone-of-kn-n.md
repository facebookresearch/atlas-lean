# Faces of the equidistant cone of KN_n

This page relates the equidistant cone of an arbitrary rooted circular split system to the equidistant cone of the complete circular split system on the same leaves. It answers which subsets of the complete cone are its faces.

**Setting.** Leaves $1, \dots, n$ and a root $0$ are placed in circular order $0, 1, \dots, n$. A *split* is a bipartition $A|B$ of $\{0, \dots, n\}$. It is *circular* if both parts are intervals of the circular order, and it *separates* $i$ and $j$ if $i$ and $j$ lie in different parts. A *rooted circular split system* $N$ with nonnegative weights $\mathbf{a} = (a_{A|B})$ defines the distance $\delta_{N,\mathbf{a}}(i,j) = \sum_{A|B \in N \text{ separating } i, j} a_{A|B}$. The network is *equidistant* if $\delta_{N,\mathbf a}(0, i)$ is the same for all leaves $i$. The *complete circular split system* $KN_n$ consists of all $\binom{n+1}{2} - 1$ circular splits (all diagonals of the $(n+1)$-gon plus the $n$ leaf splits). The *equidistant cone* of $N$ is

$$EDC_N = \{\delta_{N,\mathbf a} : \mathbf a \ge 0,\ (N, \delta_{N,\mathbf a}) \text{ equidistant}\} \subseteq \mathbb{R}^{\binom n2},$$

recorded on leaf pairs. So a point $\delta$ has one coordinate $\delta(i,j)$ for each pair of leaves $1 \le i < j \le n$.

**Theorem.** For every rooted circular split system $N$ on these leaves, $EDC_N$ is a face of $EDC_{KN_n}$, and every face of $EDC_{KN_n}$ is of this form.

## Expansion

Equidistant split networks generalize ultrametric trees. An equidistant tree metric is one where all leaves are equally far from the root, and the cone of ultrametrics on a fixed tree is a face of the space of equidistant circular metrics. Faces arise by setting split weights to zero.

## Sources

- Bryson Kagy and Seth Sullivant, "Equidistant Circular Split Networks", SIAM Journal on Applied Algebra and Geometry 9 (2025), 1–32, <https://doi.org/10.1137/24m1642263>; numbering as in arXiv:2402.11032: Corollary 4.8.
