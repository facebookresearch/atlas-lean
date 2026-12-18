# Karlin–McGregor spectral solution of the Moran model with mutation

The Moran model with two-way mutation is exactly solvable: Karlin and McGregor diagonalised its transition matrix, with explicit eigenvalues and with eigenvectors given by Hahn polynomials orthogonal for a beta-binomial stationary law.

Let $X_t \in \{0, \dots, N\}$ count allele $A$ in a haploid Moran model of size $N \ge 2$: at each step an individual to die and an individual to reproduce are chosen independently and uniformly from the current $N$ (they may coincide); the offspring is $A$ with probability $\frac{i}{N}(1-u_1) + \frac{N-i}{N}u_2$ when $X_t = i$, where $u_1, u_2 > 0$ and $u_1 + u_2 < 1$.

**Theorem (Karlin and McGregor, 1962).** Under the hypotheses above, $P$ is a birth–death matrix reversible with respect to a beta-binomial law with parameters determined by $Nu_2/(1 - u_1 - u_2)$ and $Nu_1/(1 - u_1 - u_2)$, it maps polynomials of degree $k$ in the state to polynomials of degree at most $k$, and its eigenvalues are

$$
\lambda_k = 1 - \frac{k\big((k-1)(1 - u_1 - u_2) + N(u_1 + u_2)\big)}{N^2}, \qquad k = 0, 1, \dots, N,
$$

with eigenvectors the Hahn polynomials $Q_k$ orthogonal for that law, so that $P^t(i,j) = \pi_j\sum_k\lambda_k^tQ_k(i)Q_k(j)/\|Q_k\|_\pi^2$. Sampling the parent among the survivors after the death would give a different chain with different eigenvalues.

## Depends on

- [Up-step probability of the Moran process](../../moran-model/moran-up.md)

## Proof depends on

- [Up-step probability of the Moran process](../../moran-model/moran-up.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Moran chain with independent sampling of the dying and reproducing individuals and two-way mutation.
2. Degree-preserving action on polynomials and the eigenvalue formula.
3. Reversibility, beta-binomial stationary law and the Hahn-polynomial spectral representation.

## Sources

- [S. Karlin and J. McGregor, *On a genetics model of Moran*, Proc. Cambridge Philos. Soc. 58 (1962), 299–311](https://doi.org/10.1017/s0305004100036513)
