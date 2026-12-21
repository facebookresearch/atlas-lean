# Uniform bound for a stable matrix exponential

Let $A \in \mathbb C^{n \times n}$ ($n \ge 1$) have [eigenvalues](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) $\alpha_1, \dots, \alpha_m$ satisfying $\operatorname{Re} \alpha_j \le 0$ for every $j$, and suppose every eigenvalue with $\operatorname{Re} \alpha_j = 0$ has equal algebraic multiplicity (root multiplicity of the [characteristic polynomial](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)) and geometric multiplicity ($\dim \ker(A - \alpha_j I)$, [eigenspace](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)). Let $\|\cdot\|$ be the induced Euclidean [operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md). Then there exists a constant $C > 0$ such that the [matrix exponential](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md) satisfies

$$\|\exp(t A)\| \le C \qquad \text{for every } t \ge 0.$$

## Depends on

- [Exponential of a complex square matrix](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)
- [Eigenspace of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Characteristic polynomial of an operator](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md)
- [The operator norm is submultiplicative](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md)
- [Jordan normal form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md)

## Expansion

- Prove that if $J$ is a [Jordan normal form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md) of $A$, then for every Jordan block of $J$ whose eigenvalue $\alpha_j$ has $\operatorname{Re} \alpha_j < 0$, every entry of its matrix exponential $\exp(t J_j)$ is bounded on $[0, \infty)$ (stated without proof in Teschl, 2012, Section 3.2, the paragraph before Theorem 3.4, pp. 70–71).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, AMS, 2012, Section 3.2, Corollary 3.5, Equation (3.43), p. 71; read in the author's preliminary version posted with the permission of the AMS (preface dated April 2012), SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e.
