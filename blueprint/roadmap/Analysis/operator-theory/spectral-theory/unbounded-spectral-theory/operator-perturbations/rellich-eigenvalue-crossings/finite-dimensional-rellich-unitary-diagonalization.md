# A finite Hermitian holomorphic family has analytic eigenvectors through crossings

Let H be a complex Hilbert space of finite dimension n and A(z) operator-norm holomorphic near a real t0, with A(t)*=A(t) for real t. After shrinking to a complex disk there are holomorphic scalar functions lambda_1,...,lambda_n and holomorphic vectors v_1,...,v_n such that A(z)v_j(z)=lambda_j(z)v_j(z). The v_j(z) form a basis for every complex z, and an orthonormal basis for real z; lambda_j(t) are real for real t. The index set is empty if n=0. The branches need not retain their numerical order through a crossing.

## Proof sketch

Use strong induction on n. The zero-dimensional and one-dimensional cases are immediate. If A(t0) is nonscalar, the separated cluster partition has fixed orthogonal blocks M_j0=P_j(t0)H of dimensions m_j strictly smaller than n. Let F be the simultaneous local transport, i_j:M_j0→H the inclusion, and j_j:H→M_j0 the projection P_j(t0) with its range corestricted. Set B_j(z)=j_j F(z)^-1[A(z)P_j(z)]F(z)i_j. Intertwining gives F(z)i_j(M_j0)⊂P_j(z)H, and A commutes with P_j(z), so the transformed range lies in M_j0. Thus B_j is operator-norm holomorphic; for real t, F is unitary and A(t) self-adjoint, giving a Hermitian family on the fixed Hilbert block. Apply the induction hypothesis in each lower-dimensional block and transport the resulting bases back. The complex block maps are invertible, and the real bases are orthonormal. If A(t0) is scalar, first-nonscalar Taylor reduction either makes the family scalar, where a fixed orthonormal basis works, or gives B(t0) nonscalar. Apply the nonscalar case just constructed at dimension n, which uses only the lower-dimensional induction hypotheses. The same vectors diagonalize A, with eigenvalues a(z)+(z-t0)^q mu_j(z). No circular invocation of the full n-dimensional theorem is used.

## Depends on

- [Holomorphic bounded-operator families](../bounded-holomorphy-and-graph-models/bounded-holomorphic-operator-family.md)
- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../bounded-operators/hilbert-adjoint-operator.md)
- [Finite-dimensional vector space](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Proof depends on

- [Separated initial eigenvalues give smaller orthogonal spectral blocks](separated-finite-hermitian-cluster-partition.md)
- [A finite orthogonal projection partition admits simultaneous local unitary transport](simultaneous-local-unitary-block-transport.md)
- [A scalar initial value reduces to a nonscalar leading Hermitian coefficient](first-nonscalar-taylor-reduction.md)
- [Every finite-dimensional real or complex inner product space has an orthonormal basis](../../../../../hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)
- [A self-adjoint finite spectral cluster reduces to a holomorphic Hermitian matrix family](../unitary-transport-and-rellich-crossings/hermitian-fixed-spectral-cluster-reduction.md)
- [The Riesz projection has bounded operator-domain range and commutes with A](../riesz-projections-and-eigenvalue-variation/riesz-projection-domain-and-commutation.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), II §6.1 Theorem 6.1 and the full symmetry-preserving finite reduction recipe, printed pp. 120–121; II §6.2 analytic orthonormal eigenvectors, printed p. 122; explicit dimension induction replacing the source earlier algebroidal reduction.
