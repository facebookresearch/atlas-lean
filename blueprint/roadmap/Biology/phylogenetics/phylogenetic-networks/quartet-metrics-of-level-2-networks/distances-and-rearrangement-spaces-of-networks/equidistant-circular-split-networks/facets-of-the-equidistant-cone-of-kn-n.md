# Facets of the equidistant cone of KN_n

This page concerns the cone of leaf-pair distances that come from equidistant weightings of the complete rooted circular split system on $n$ leaves. It answers which linear inequalities define the facets of that cone.

**Setting.** Leaves $1, \dots, n$ and a root $0$ are placed in circular order $0, 1, \dots, n$. A *split* is a bipartition $A|B$ of $\{0, \dots, n\}$. It is *circular* if both parts are intervals of the circular order, and it *separates* $i$ and $j$ if $i$ and $j$ lie in different parts. A *rooted circular split system* $N$ with nonnegative weights $\mathbf{a} = (a_{A|B})$ defines the distance $\delta_{N,\mathbf{a}}(i,j) = \sum_{A|B \in N \text{ separating } i, j} a_{A|B}$. The network is *equidistant* if $\delta_{N,\mathbf a}(0, i)$ is the same for all leaves $i$. The *complete circular split system* $KN_n$ consists of all $\binom{n+1}{2} - 1$ circular splits (all diagonals of the $(n+1)$-gon plus the $n$ leaf splits). The *equidistant cone* of $N$ is

$$EDC_N = \{\delta_{N,\mathbf a} : \mathbf a \ge 0,\ (N, \delta_{N,\mathbf a}) \text{ equidistant}\} \subseteq \mathbb{R}^{\binom n2},$$

recorded on leaf pairs. So a point $\delta$ has one coordinate $\delta(i,j)$ for each pair of leaves $1 \le i < j \le n$. For leaves $i < j < k < l$, the *Kalmanson conditions* are the inequalities $\delta(i,j) + \delta(k,l) \le \delta(i,k) + \delta(j,l)$ and $\delta(i,l) + \delta(j,k) \le \delta(i,k) + \delta(j,l)$.

**Theorem.** With $[i,j] = \{i, \dots, j\}$, the facets of $EDC_{KN_n}$ are given by

$$\delta(1,i) \le \delta(1,i+1),\qquad \delta(i,n) \le \delta(i-1,n) \qquad (i \in [2, n-1]),$$

$$\delta(i-1, i+1) \le \delta(i-1,i) + \delta(i, i+1) \qquad (i \in [2, n-1]),$$

$$\delta(i,j) + \delta(i-1, j+1) \le \delta(i, j+1) + \delta(i-1, j) \qquad (i < j \in [2, n-1]),$$

the left, right, triangle and covering inequalities.

## Expansion

The left and right inequalities say that distances from the two extreme leaves grow along the circle. The covering inequalities are the Kalmanson conditions that remain irredundant once equidistance is imposed.

## Sources

- Bryson Kagy and Seth Sullivant, "Equidistant Circular Split Networks", SIAM Journal on Applied Algebra and Geometry 9 (2025), 1–32, <https://doi.org/10.1137/24m1642263>; numbering as in arXiv:2402.11032: Theorem 4.1.
