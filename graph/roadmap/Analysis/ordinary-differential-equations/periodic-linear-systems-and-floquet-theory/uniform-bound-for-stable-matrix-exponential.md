# Uniform bound for a stable matrix exponential

Let $A \in \mathbb C^{n \times n}$ ($n \ge 1$) have [eigenvalues](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) $\alpha_1, \dots, \alpha_m$ satisfying $\operatorname{Re} \alpha_j \le 0$ for every $j$, and suppose every eigenvalue with $\operatorname{Re} \alpha_j = 0$ has equal algebraic multiplicity (root multiplicity of the [characteristic polynomial](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)) and geometric multiplicity ($\dim \ker(A - \alpha_j I)$, [eigenspace](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)). Let $\|\cdot\|$ be the induced Euclidean [operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md). Then there exists a constant $C > 0$ such that the [matrix exponential](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md) satisfies

$$\|\exp(t A)\| \le C \qquad \text{for every } t \ge 0.$$

## Depends on

- [Exponential of a complex square matrix](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)
- [Eigenspace of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Natural number rank of a module](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/module-finrank.md): the dimension of the eigenspace over $\mathbb C$.
- [Characteristic polynomial of a square matrix](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/matrix-charpoly.md)
- [Root multiplicity of a polynomial](../../../Algebra/zeros-of-polynomials/subspace-polynomials-over-finite-fields/root-multiplicity.md): the algebraic multiplicity of each eigenvalue.
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md)
- [The operator norm is submultiplicative](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md)
- [Schur decomposition of a complex square matrix](../../../LinearAlgebra/matrix-decompositions/schur-decomposition/exists-unitary-group-is-upper-triangular.md): a triangular representation over $\mathbb C$.
- [The determinant of a linear map is the determinant of its matrix in any basis](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det-to-matrix.md)
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): the diagonal factors of the characteristic polynomial in a triangular basis.
- [Jordan normal form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md)
- [Entries of a Jordan block](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/jordan-block-apply.md): the diagonal and superdiagonal entries.
- [Exponential decay bound for a Hurwitz matrix exponential](exponential-decay-bound-for-hurwitz-matrix-exponential.md): the bound at rate $0$ for each block with eigenvalue of strictly negative real part.
- [Exponential of a time-scaled Jordan block](../one-parameter-groups-of-matrices/exponential-of-a-jordan-block.md): the scalar exponential on a block of size one.
- [Modulus of the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Intertwining passes to the exponential](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/exp-mul-eq-mul-exp-of-mul-eq.md): the block inclusions and the change of basis.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, AMS, 2012, Section 3.2, Corollary 3.5, Equation (3.43), p. 71; read in the author's preliminary version posted with the permission of the AMS (preface dated April 2012), SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e.
