# Strict orthant counts for the Laplacian on a box

Let $d\ge 2$ be an integer, let $a_j>0$ for $1\le j\le d$, and set $B=\prod_{j=1}^{d}(0,a_j)$. For $b\in\{D,N\}$ and $\lambda\in\mathbb R$, let $N_b(B;\lambda)$ count the eigenvalues strictly below $\lambda$, with multiplicity, of the variational Dirichlet ($D$) or Neumann ($N$) Laplacian $-\Delta$ on $B$. The Neumann realization uses the energy $\int_B |\nabla u|^2\,dx$ on $H^1(B)$, the space of square-integrable functions with square-integrable weak gradient. Set $r_D=1$ and $r_N=0$. Then

$$
N_b(B;\lambda)=\#\left\{m\in\mathbb Z^d:\ m_j\ge r_b\text{ for }1\le j\le d,\quad \pi^2\sum_{j=1}^d\frac{m_j^2}{a_j^2}<\lambda\right\}.
$$

## Depends on

- [Eigenvalue counting function](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/counting-function.md)
- [Dirichlet spectrum of an open set](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/is-dirichlet-spectrum.md)

## Proof depends on

None.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf), University of Toronto online textbook, snapshot of 7 June 2021 (PDF © 2026), §13.2.2, Theorem 13.2.2, p. 365, and (13.2.3)–(13.2.6), p. 364.
