# Covering an action ball by resonant blocks

In the steep analytic setting take a real ball $B=B(I_0,R)\subset U$ and $K\ge1$. A maximal $K$-lattice of rank $j$ is a subgroup $\Lambda\subseteq\mathbb Z^n$ with a basis of $j$ vectors of $\ell^1$ length at most $K$, not contained properly in a lattice of the same rank. Write $L_\Lambda$ for its real span and $|\Lambda|$ for the Euclidean $j$-volume of a fundamental parallelepiped.

For $0<\lambda_1<\cdots<\lambda_{n-1}<w$, assign a rank-$j$ lattice, $1\le j<n$, the width $\delta_\Lambda=\lambda_j/|\Lambda|$. Group its resonant zone with those of equal rank:

$$
Z_\Lambda=\{I\in B:\|\Pi_{L_\Lambda}\omega(I)\|<\delta_\Lambda\},\qquad
Z_j=\bigcup_{\operatorname{rank}\Lambda=j}Z_\Lambda.
$$

Here $\omega=\nabla h$, $\|\omega\|\ge w>0$ and $\Pi$ denotes orthogonal projection. Set $Z_0=B$ and $Z_n=\varnothing$. Remove the next rank to obtain $B_\Lambda=Z_\Lambda\setminus Z_{j+1}$ and $B_j=Z_j\setminus Z_{j+1}$ for $0\le j<n$. In particular $B_0$ excludes every rank-one zone. These blocks cover the ball:

$$
B=B_0\cup\cdots\cup B_{j-1}\cup Z_j\quad(1\le j\le n),
\qquad B=\bigcup_{i=0}^{n-1} B_i.
$$

## Depends on

- [Analytic action–angle data](analytic-action-angle-data.md) for the frequency and lower bound.
- [Orthogonal projection](../../../Geometry/euclidean-geometry/distances-and-projections/orthogonal-projections-onto-affine-subspaces/the-affine-orthogonal-projection-map.md)

## Proof depends on

None.

## Sources

- M. Guzzo, L. Chierchia and G. Benettin, [*The Steep Nekhoroshev’s Theorem*](https://arxiv.org/pdf/1403.6776v1#page=7), §2.1, p. 7, footnote 7 and (18); §2.2, pp. 8–9, (37)–(41). [Communications in Mathematical Physics 342 (2016)](https://doi.org/10.1007/s00220-015-2555-x).
