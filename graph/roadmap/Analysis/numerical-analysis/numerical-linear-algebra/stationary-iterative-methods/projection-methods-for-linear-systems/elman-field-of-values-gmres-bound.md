# Elman field-of-values convergence bound for nonsymmetric GMRES

For a real nonsymmetric linear system whose symmetric part is positive definite, GMRES residuals decrease at least geometrically at a rate determined solely by the distance from the field of values to the origin and the norm of $A$.

Let $A \in \mathbb{R}^{n \times n}$ be positive real, meaning its symmetric part $M = \frac{1}{2}(A + A^T)$ is symmetric positive definite with smallest eigenvalue

$$
\mu = \lambda_{\min}(M) = \min_{x \in \mathbb{R}^n \setminus \{0\}} \frac{\langle A x, x \rangle}{\|x\|_2^2} > 0.
$$

For any $b, x_0 \in \mathbb{R}^n$ with initial residual $r_0 = b - A x_0$, the $k$-th GMRES residual $r_k = b - A x_k$ ($k \ge 0$) satisfies

$$
\|r_k\|_2 \le \Bigl( 1 - \frac{\mu^2}{\|A\|_2^2} \Bigr)^{k/2} \|r_0\|_2.
$$

Because $0 < \mu \le \|A\|_2$, the factor $(1 - \mu^2 / \|A\|_2^2)^{1/2} < 1$ guarantees monotonic geometric convergence even when $A$ is highly nonnormal and eigenvalue-based bounds fail. The proof compares each GMRES iterate against one step of minimal-residual iteration (which minimizes $\|r_j - \alpha A r_j\|_2$ over $\alpha \in \mathbb{R}$, giving $\|r_{k+1}\|_2^2 \le (1 - \langle A r_k, r_k \rangle^2 / (\|A r_k\|_2^2 \|r_k\|_2^2)) \|r_k\|_2^2$).

## Depends on

- [GMRES iterate](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/gmres/is-gmresiterate.md)
- [The GMRES polynomial bound](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/gmres/rss-le-of-is-gmresiterate.md)
- [Krylov subspace](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/conjugate-gradient-method/krylov.md)

## Proof depends on

- [Convergence of the minimal residual iteration](minimal-residual-iteration-converges.md)
- [The GMRES polynomial bound](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/gmres/rss-le-of-is-gmresiterate.md)

## Sources

- [S. C. Eisenstat, H. C. Elman, and M. H. Schultz, Variational iterative methods for nonsymmetric systems of linear equations, *SIAM J. Numer. Anal.* 20 (1983), 345–357](https://doi.org/10.1137/0720023), Theorem 3.3, p. 350.
- [Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003](https://doi.org/10.1137/1.9780898718003), Section 5.3.2, inequality (5.15), p. 142, and Section 6.11.4, Theorem 6.30, p. 216.
