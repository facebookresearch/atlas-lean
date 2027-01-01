# Stability of periodic linear systems from Floquet multipliers

Let $n \ge 1$ and $T > 0$, and let $A : \mathbb{R} \to \mathbb{R}^{n \times n}$ be continuous and $T$-periodic, $A(t + T) = A(t)$ for every $t \in \mathbb{R}$. For $t_0 \in \mathbb{R}$ let $\Pi(\cdot, t_0) : \mathbb{R} \to \mathbb{R}^{n \times n}$ be the principal matrix solution of $\dot x = A(t) x$ at $t_0$, the solution of $\partial_t \Pi(t, t_0) = A(t)\, \Pi(t, t_0)$ with $\Pi(t_0, t_0) = I$, so that $t \mapsto \Pi(t, t_0) x_0$ is the solution with value $x_0$ at $t_0$. Call a function $x : \mathbb{R} \to \mathbb{R}^n$ a solution if it is differentiable with $\dot x(t) = A(t) x(t)$ for every $t \in \mathbb{R}$; the system is **stable** if every solution is bounded on $[0, \infty)$, and **asymptotically stable** if every solution satisfies $x(t) \to 0$ as $t \to \infty$. For $s \in \mathbb{R}$ let $M(s) = \Pi(s + T, s)$ be the monodromy matrix at $s$, fix $t_0 \in \mathbb{R}$, and let $Q : \mathbb{R} \to \mathbb{C}^{n \times n}$ satisfy $\exp(T Q(s)) = M(s)$ and $Q(s + T) = Q(s)$ for every $s \in \mathbb{R}$, where $\exp$ is the matrix exponential. The Floquet multipliers are the eigenvalues $\rho_j$ of $M(t_0)$ and the Floquet exponents are the eigenvalues $\gamma_j$ of $Q(t_0)$, acting on $\mathbb{C}^n$. For an eigenvalue $\lambda$ of a matrix $N \in \mathbb{C}^{n \times n}$, its algebraic multiplicity is its multiplicity as a root of $\det(N - z I)$ and its geometric multiplicity is the dimension of its eigenspace $\ker(N - \lambda I)$.

1. The system is stable if either of the following holds:
   - every Floquet multiplier satisfies $|\rho_j| \le 1$, and every Floquet multiplier with $|\rho_j| = 1$ has equal algebraic and geometric multiplicities as an eigenvalue of $M(t_0)$;
   - every Floquet exponent satisfies $\operatorname{Re} \gamma_j \le 0$, and every Floquet exponent with $\operatorname{Re} \gamma_j = 0$ has equal algebraic and geometric multiplicities as an eigenvalue of $Q(t_0)$.
2. The system is asymptotically stable if every Floquet multiplier satisfies $|\rho_j| < 1$, and also if every Floquet exponent satisfies $\operatorname{Re} \gamma_j < 0$.

## Depends on

- [Fundamental matrix of a linear system](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): the principal matrix solution $\Pi(\cdot, t_0)$.
- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Eigenspace of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md): the matrix exponential is the sum of the series with terms $X^k/k!$.
- [Characteristic polynomial of an operator](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md): algebraic multiplicity counts a root of this polynomial.
- [Geometric multiplicities of matrix products AB and BA agree](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-of-the-products-ab-and-ba/nonzero-eigenvalues-of-ab-and-ba/finrank-eigenspace-mul-eq-3.md): geometric multiplicity as an eigenspace dimension.
- [Complex eigenvalues of a real linear map](../../../Dynamics/smooth-dynamics/stable-manifold-theorem/complex-eigenvalues.md): the roots for the real monodromy matrix are counted with multiplicity over $\mathbb C$.

## Proof depends on

- [Floquet's theorem](floquet-s-theorem.md)
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Eigenspaces of the matrix exponential](matrix-exponential-eigenvalues-and-jordan-structure.md)
- [Jordan block sizes and eigenvalue multiplicities of the unit-time map](../one-parameter-groups-of-matrices/jordan-block-sizes-and-multiplicities-of-the-unit-time-map.md): use both multiplicity sums when different exponents give one multiplier.
- [Stability criteria for autonomous linear systems](autonomous-linear-stability-criteria.md)

## Expansion

- Prove that the $T$-periodic matrix function $t \mapsto P(t, t_0)$ in Floquet's factorization $\Pi(t, t_0) = P(t, t_0) \exp((t - t_0) Q(t_0))$ is bounded on $\mathbb R$ (stated without proof in Teschl, 2012, Section 3.6, before Corollary 3.17, p. 93).
- Prove that, since the [eigenvalues](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) of $M(t_0) = \exp(T Q(t_0))$ are the numbers $\rho_j = e^{T \gamma_j}$ by the [eigenspace formula for the matrix exponential](matrix-exponential-eigenvalues-and-jordan-structure.md), every $\gamma_j$ satisfies $\operatorname{Re} \gamma_j \le 0$ (respectively $< 0$) if and only if every $\rho_j$ satisfies $|\rho_j| \le 1$ (respectively $< 1$) (stated without proof in Teschl, 2012, Section 3.6, before Corollary 3.17, p. 93).
- Prove that every eigenvalue $\gamma_j$ of $Q(t_0)$ with $\operatorname{Re} \gamma_j = 0$ has equal algebraic and geometric multiplicities if and only if every eigenvalue $\rho_j$ of $M(t_0)$ with $|\rho_j| = 1$ has equal algebraic and geometric multiplicities, by the [multiplicity sums for the unit-time map](../one-parameter-groups-of-matrices/jordan-block-sizes-and-multiplicities-of-the-unit-time-map.md) (stated without proof in Teschl, 2012, Section 3.6, before Corollary 3.17, p. 93).
- Prove that the system is stable (respectively asymptotically stable) when $\dot y = Q(t_0) y$ is, because every solution is $\Pi(t, t_0) x_0 = P(t, t_0) \exp((t - t_0) Q(t_0)) x_0$ with $P$ bounded, and apply the [stability criteria for autonomous linear systems](autonomous-linear-stability-criteria.md) to $Q(t_0)$ (stated without proof in Teschl, 2012, Section 3.6, before Corollary 3.17, p. 93).

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society (2012), Corollary 3.17, §3.6, p. 93, with the definition of stable and asymptotically stable linear systems in §3.2, p. 71, in the
  [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf).
