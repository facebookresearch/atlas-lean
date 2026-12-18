# Hopkins' degree-2 centrality SDP and certifiable centrality

Hopkins' centrality SDP is a degree-2 semidefinite relaxation over $(d + k + 1) \times (d + k + 1)$ positive semidefinite matrices that certifies whether a candidate vector $x \in \mathbb{R}^d$ is central relative to $k$ multivariate block means at radius $r$.

Let $d \ge 1$, $k \ge 1$, $Z_1, \dots, Z_k, x \in \mathbb{R}^d$, and $r > 0$. Hopkins' **centrality SDP** (Definition 2.6) maximizes $\frac{1}{k} \sum_{i=1}^k b_i$ over $(d + k + 1) \times (d + k + 1)$ positive semidefinite matrices of block form

$$
Y(B, W, U, b, u) = \begin{pmatrix} 1 & b^\top & u^\top \\ b & B & W \\ u & W^\top & U \end{pmatrix} \succeq 0,
$$

where $B \in \mathbb{R}^{k \times k}$, $U \in \mathbb{R}^{d \times d}$, $W \in \mathbb{R}^{k \times d}$, $b \in \mathbb{R}^k$, and $u \in \mathbb{R}^d$, subject to the linear constraints $B_{ii} \le 1$ for $i = 1, \dots, k$, $\operatorname{Tr}(U) \le 1$, and $\langle Z_i - x, W_i \rangle \ge r \, b_i$ for $i = 1, \dots, k$ (where $W_i^\top$ is the $i$-th row of $W$).

For $p \in [0, 1]$, a vector $x \in \mathbb{R}^d$ is called **certifiably $(r, p)$-central** with respect to $Z_1, \dots, Z_k$ (Definition 2.7) if the optimum value of this centrality SDP is at most $p$, relaxing the majority-block directional centrality condition of the Lugosi–Mendelson tournament.

## Depends on

- [Lugosi–Mendelson median-of-means tournament estimator](median-of-means-tournament-estimator.md)

## Proof depends on

- [Lugosi–Mendelson median-of-means tournament estimator](median-of-means-tournament-estimator.md)

## Sources

- S. B. Hopkins, *Mean estimation with sub-Gaussian rates in polynomial time*, The Annals of Statistics 48(2) (2020), 1193–1213, Definition 2.6 and Definition 2.7. <https://doi.org/10.1214/19-AOS1843>
