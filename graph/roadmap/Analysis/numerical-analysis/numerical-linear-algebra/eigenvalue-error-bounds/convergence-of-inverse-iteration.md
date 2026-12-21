# Convergence of inverse iteration

Let $A$ be an $n \times n$ complex matrix and let $\sigma \in \mathbb{C}$ be a shift that is not an eigenvalue of $A$. Suppose that exactly one eigenvalue $\lambda_1$ of $A$ is closest to $\sigma$, that is, $|\lambda_1 - \sigma| < |\lambda - \sigma|$ for every other eigenvalue $\lambda$ of $A$, and that $\lambda_1$ is semisimple (its algebraic and geometric multiplicities agree). Let $P_1$ be the [spectral projector](spectral-projectors.md) of $A$ associated with $\lambda_1$, and let $v_0$ be a vector with $P_1 v_0 \ne 0$. Then the inverse iterates $w_k = (A - \sigma I)^{-k} v_0$ satisfy

$$(\lambda_1 - \sigma)^k\, w_k \to P_1 v_0 \quad (k \to \infty), \qquad \text{hence} \qquad \frac{w_k^* A\, w_k}{w_k^* w_k} \to \lambda_1 ,$$

and $P_1 v_0$ is an eigenvector of $A$ for $\lambda_1$. When $A$ has another eigenvalue, let $|\lambda_2 - \sigma|$ be the smallest distance from $\sigma$ to an eigenvalue other than $\lambda_1$; then for every $k \ge n$ the error $\|(\lambda_1 - \sigma)^k w_k - P_1 v_0\|$ is at most a polynomial in $k$ times

$$\rho^k, \qquad \rho = \frac{|\lambda_1 - \sigma|}{|\lambda_2 - \sigma|} < 1 .$$

Normalizing each iterate, as Algorithm 4.2 of the source does, changes $w_k$ only by a nonzero scalar, so the normalized vectors converge in direction to $P_1 v_0$ at the same rate, and the convergence is fast when $\sigma$ is much closer to $\lambda_1$ than to any other eigenvalue.

Proof: inverse iteration is the power method for $B = (A - \sigma I)^{-1}$. The eigenvalues of $B$ are the numbers $\mu = 1/(\lambda - \sigma)$ for the eigenvalues $\lambda$ of $A$, with the same generalized eigenspaces: $B - \mu I = -\mu B (A - \lambda I)$ with $-\mu B$ invertible and commuting with $A - \lambda I$, so $\operatorname{Null}(B - \mu I)^l = \operatorname{Null}(A - \lambda I)^l$ for every $l$, and the uniqueness of the direct-sum decomposition makes $P_1$ the spectral projector of $B$ for $1/(\lambda_1 - \sigma)$. Hence $B$ has the unique eigenvalue $1/(\lambda_1 - \sigma)$ of largest modulus, it is semisimple, and the ratio of the subdominant to the dominant modulus is $\rho$. The convergence of the power method for $B$ gives the claims.

## Depends on

- [Spectral projectors of a square matrix](spectral-projectors.md)

## Proof depends on

- [Convergence of the power method](convergence-of-the-power-method.md)
- [Rate of convergence of the power iterates](power-iterates-converge-at-the-rate-of-the-subdominant-eigenvalues.md)
- [Eigenvalues of the inverse matrix](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-of-the-inverse/inverse-eigenvalues.md)

## Related topics

- [Convergence of the power method with max-component normalization](normalized-power-method-converges.md)
- [Rayleigh quotient error and the spectral gap](rayleigh-quotient-error-and-the-spectral-gap.md): how good the Rayleigh quotient of an approximate eigenvector is.

## Sources

- Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition, SIAM, 2011, Section 4.1.3, Inverse Iteration: Algorithm 4.2 (inverse power method) and the convergence factor (4.5), with Section 4.1.1, Theorem 4.1 and its proof for the power method. <https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf>
- T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition, Section 8.3, Inverse iteration: Theorem 8.3.1, the orderings (8.3.3)–(8.3.4) and Section 8.3.2 (convergence rate). <https://fncbook.com/inviter>
