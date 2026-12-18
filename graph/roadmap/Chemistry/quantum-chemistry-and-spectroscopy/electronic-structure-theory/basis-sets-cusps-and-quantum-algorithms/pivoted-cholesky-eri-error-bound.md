# Pivoted Cholesky Error Bound for Two-Electron Integral Matrices

Pivoted incomplete Cholesky decomposition of the positive semidefinite two-electron integral matrix, stopped once the largest residual diagonal is at most $\delta$, gives a low-rank factorization in which every matrix entry has error at most $\delta$.

Let $\chi_1,\dots,\chi_K$ be real square-integrable basis functions on $\mathbb{R}^3$ with $\chi_\mu\chi_\nu\in L^{6/5}(\mathbb{R}^3)$, and let $V$ be the $n\times n$ matrix, $n=K^2$, indexed by pairs $p=(\mu\nu)$, $q=(\lambda\sigma)$ with

$$
V_{pq}=(\mu\nu|\lambda\sigma)=\int\int\frac{\chi_\mu(x)\chi_\nu(x)\chi_\lambda(y)\chi_\sigma(y)}{|x-y|}\,dx\,dy .
$$

Then $V$ is real symmetric positive semidefinite, being the Gram matrix of the products $\chi_\mu\chi_\nu$ in the Coulomb form.

More generally let $V$ be any real symmetric positive semidefinite $n\times n$ matrix and $\delta\ge0$. Pivoted Cholesky sets $R^{(0)}=V$ and, for $k=1,2,\dots$: if $\max_iR^{(k-1)}_{ii}\le\delta$ stop with $m=k-1$; otherwise choose $p_k$ with $R^{(k-1)}_{p_kp_k}=\max_iR^{(k-1)}_{ii}$, set $L_k=R^{(k-1)}e_{p_k}/\sqrt{R^{(k-1)}_{p_kp_k}}$ and $R^{(k)}=R^{(k-1)}-L_kL_k^{\top}$. Then each $R^{(k)}$ is positive semidefinite with $\operatorname{rank}R^{(k)}=\operatorname{rank}V-k$, the procedure stops after $m\le\operatorname{rank}V$ steps, and

$$
V-\sum_{k=1}^{m}L_kL_k^{\top}=R^{(m)}\succeq0,\qquad \Bigl|V_{ij}-\sum_{k=1}^{m}L_k(i)L_k(j)\Bigr|\le\sqrt{R^{(m)}_{ii}R^{(m)}_{jj}}\le\delta\quad\text{for all }i,j .
$$

In particular the trace error is at most $n\delta$, and for $\delta=0$ the factorization is exact with $m=\operatorname{rank}V$.

## Context

Cholesky decomposition of the electron-repulsion integral matrix is a standard way to compress the four-index integrals with a rigorous, user-controlled accuracy. The entrywise bound follows from positivity alone and needs no auxiliary basis.

## Depends on

None.

## Proof depends on

None.

## Expansion

The key step is that $R^{(k)}$ is the Schur complement of a positive pivot in a positive semidefinite matrix, hence positive semidefinite, and its $p_k$-th row and column vanish, which lowers the rank by one. Positive semidefiniteness implies the $2\times2$ principal minors are nonnegative, giving $|R_{ij}|\le\sqrt{R_{ii}R_{jj}}$, and the stopping rule bounds every diagonal entry by $\delta$. Positive semidefiniteness of the integral matrix follows from the positive definiteness of the Coulomb form on $L^{6/5}$. Prerequisites are the Schur complement criterion for positive semidefinite block matrices, rank additivity under rank-one Schur updates, and the Fourier positivity of the Coulomb kernel.

## Sources

- N. H. F. Beebe and J. Linderberg, Simplifications in the generation and transformation of two-electron integrals in molecular calculations, Int. J. Quantum Chem. 12 (1977) 683-705. [doi:10.1002/qua.560120408](https://doi.org/10.1002/qua.560120408)
