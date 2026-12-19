# A nested simplex gives an exact slack-matrix factorization

**Lemma (Vavasis, §2, Theorem 3, simplex-to-factorization direction).** Let $k\ge 1$. Let $P=\{x\in\mathbb R^{k-1}:Mx\ge b\}$, where $M\in\mathbb R^{r\times(k-1)}$, $b\in\mathbb R^r$, the inequalities are coordinatewise, and $[M\;b]$ has rank $k$. Let $x_1,\ldots,x_m\in P$ affinely span $\mathbb R^{k-1}$. If a $(k-1)$-simplex contained in $P$ contains every $x_i$, then the matrix $A$ with entries $A_{ij}=(Mx_i-b)_j$ has rank $k$ and admits a nonnegative factorization of inner dimension $k$.

## Proof

Let $W_0$ have rows $(x_i^\top,1)$ and let $H_0$ have top block $M^\top$ and bottom row $-b^\top$. Then $A=W_0H_0$. The affine-span hypothesis gives $W_0$ full column rank, and the augmented-matrix hypothesis gives $H_0$ full row rank, so $A$ has rank $k$.

Write the simplex vertices as $g_1,\ldots,g_k$, and let $G$ have columns $(g_j,1)$ written as column vectors. Since the vertices are affinely independent, $G$ is invertible. The matrix $H_0^\top G$ gives the slacks of the simplex vertices and is nonnegative because the vertices lie in $P$. The columns of $G^{-1}W_0^\top$ give the barycentric coordinates of the $x_i$ and are nonnegative because the simplex contains them. Taking $Q=G^\top$ in the change-of-basis criterion gives the desired factors $W_0Q^{-1}$ and $QH_0$.

## Proof depends on

- [Change-of-basis criterion for exact nonnegative matrix factorization](exact-nmf-change-of-basis.md)

## Sources

- S. A. Vavasis, *On the complexity of nonnegative matrix factorization*, SIAM Journal on Optimization 20(3) (2009), §2, definition of INTERMEDIATE SIMPLEX and Theorem 3, including equations (1)–(2) and the preceding rank verification; proof of Theorem 1 for the factorization criterion ([arXiv v2](https://arxiv.org/pdf/0708.4149v2), pp. 3–5). <https://doi.org/10.1137/070709967>
