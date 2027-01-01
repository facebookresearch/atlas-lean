# Exact norm error of a projection compressed to a subspace of equal dimension

Let $H$ be a complex Hilbert space and $P,E$ orthogonal projections on
$H$ of the same finite rank $r\ge1$. Write $F=\operatorname{ran}E$ and
let $a_1,\ldots,a_r\in[0,1]$ be the eigenvalues of the compression
$EPE|_F:F\to F$, counted with multiplicity, including its zero eigenvalues.

Then the operator norm on $H$ satisfies

$$
\|P-EPE\|=
\max_{1\le j\le r}\frac{1-a_j+\sqrt{(1-a_j)(1+3a_j)}}{2}.
$$

An eigenvalue zero of the compression gives error one. If every
eigenvalue is one, the error is zero. No extra dimension beyond the
span of the two ranges is required.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Orthogonal projection](../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)
- [Eigenvalues and eigenvectors](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Bounded linear operators and their operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Existence of an orthonormal basis in finite dimension](../../../hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)
- [Spectral theorem for normal matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)
- [Orthogonal decomposition along an orthonormal family](../../../hilbert-spaces/separable-hilbert-spaces/orthogonal-decomposition-along-an-orthonormal-family.md)

## Expansion

Split off the common range directions and the zero eigenvalues before
forming two-dimensional blocks. Use the Hilbert norm for the orthogonal
sum of the blocks.

## Sources

This compression formula is derived here by orthogonal decomposition.
