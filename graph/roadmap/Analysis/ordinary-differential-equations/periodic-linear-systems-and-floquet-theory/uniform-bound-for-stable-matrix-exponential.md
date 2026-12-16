# Uniform bound for a stable matrix exponential

Let $A \in \mathbb C^{n \times n}$ ($n \ge 1$) have eigenvalues $\alpha_1, \dots, \alpha_m$ satisfying $\operatorname{Re} \alpha_j \le 0$ for every $j$, and suppose every eigenvalue with $\operatorname{Re} \alpha_j = 0$ has equal algebraic multiplicity (root multiplicity of the [characteristic polynomial](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)) and geometric multiplicity ($\dim \ker(A - \alpha_j I)$, [eigenspace](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)). Let $\|\cdot\|$ be the induced Euclidean operator norm. Then there exists a constant $C > 0$ such that the [matrix exponential](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md) satisfies

$$\|\exp(t A)\| \le C \qquad \text{for every } t \ge 0.$$

## Depends on

- [Exponential of a complex square matrix](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)
- [Eigenspace of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Characteristic polynomial of an operator](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)

## Proof depends on

- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md)
- [The operator norm is submultiplicative](../../operator-theory/bounded-operators/operator-norm-submultiplicative.md)

## Expansion

- Prove that in Jordan canonical form $A = U J U^{-1}$, every Jordan block of $J$ for an eigenvalue with $\operatorname{Re} \alpha_j = 0$ has size $1$ (Teschl, 2012, Section 3.2, Theorem 3.4, p. 71).
- Prove that for every Jordan block $J_j$ of $J$ with $\operatorname{Re} \alpha_j < 0$, every entry of $\exp(t J_j)$ is bounded on $[0, \infty)$ (Teschl, 2012, Section 3.2, Corollary 3.5, Equation (3.43), p. 71).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, AMS, 2012, Section 3.2, Corollary 3.5, Equation (3.43), p. 71.
