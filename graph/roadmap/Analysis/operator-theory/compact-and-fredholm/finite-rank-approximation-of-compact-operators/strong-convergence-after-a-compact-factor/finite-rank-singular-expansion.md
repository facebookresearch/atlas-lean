# Singular expansion of a finite-rank operator on a complex Hilbert space

Let $H$ be a separable complex Hilbert space with inner product linear in the second argument. Let $F:H\to H$ be a bounded linear operator whose range has finite dimension $N$ over $\mathbb C$.

The finite-rank case of the expansion attributed to Teschl (not read; unverified) asserts that there are positive real numbers $s_1,\ldots,s_N$ and two orthonormal families $(v_j)_{j=1}^N$ and $(u_j)_{j=1}^N$ in $H$ such that

$$
Fx=\sum_{j=1}^N s_j\langle v_j,x\rangle u_j\qquad(x\in H).
$$

Each family separately consists of pairwise orthogonal unit vectors. For $F=0$, $N=0$ and the sum is empty.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Positive-definite real or complex inner product](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Range of a linear map as a subspace of its target](../../../../../Algebra/modules/range-linear-map.md)
- [Dimension of a finite-dimensional vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Adjoint of a bounded operator between Hilbert spaces](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Range-basis expansions of a finite-rank operator and its adjoint](../range-basis-expansions-of-an-operator-and-its-adjoint.md)
- Completeness of finite-dimensional complex normed spaces (`FiniteDimensional.completeSpace`).
- The finite-dimensional spectral theorem for self-adjoint operators (`LinearMap.IsSymmetric.eigenvectorBasis` and `LinearMap.IsSymmetric.apply_eigenvectorBasis`).

## Sources

- [Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*][teschl2014mathematical], 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §6.2, Theorem 6.7, (6.7), p. 161, and its finite-rank use in the proof of Lemma 6.9, p. 162 (not read; unverified).
- Mathlib, [completeness in finite dimension](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/FiniteDimension.lean#L534-L543) and [orthonormal eigenbasis for a self-adjoint operator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Spectrum.lean#L292-L320).

[teschl2014mathematical]: https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=173

## Related topics

- [Singular value expansion of a compact operator](../../ill-posed-problems-and-regularization/regularization-of-ill-posed-linear-equations/singular-value-expansion-of-a-compact-operator.md) treats real Hilbert spaces and allows infinite rank.
