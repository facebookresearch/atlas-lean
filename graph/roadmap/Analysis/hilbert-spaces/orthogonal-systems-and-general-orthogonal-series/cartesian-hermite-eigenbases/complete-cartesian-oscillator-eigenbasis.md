# The complete Cartesian oscillator eigenbasis

Fix $\omega>0$. The Cartesian products $\Psi_{\alpha,\omega}$ form an orthonormal basis of $L^2(\mathbb R^3;\mathbb C)$ with Lebesgue measure: their pairwise inner products are $1$ for equal indices and $0$ otherwise, and their finite complex linear combinations are dense in the $L^2$ norm. They are eigenfunctions of the isotropic harmonic oscillator, with

$$
\left(-\sum_{j=1}^3\partial_{x_j}^2+\omega^2|x|^2\right)\Psi_{\alpha,\omega}
=\omega\bigl(2(n_1+n_2+n_3)+3\bigr)\Psi_{\alpha,\omega}.
$$

Thus the basis energies range over $(2N+3)\omega$ for $N=0,1,2,\ldots$.

## Depends on

- [Scaled Cartesian Hermite products in three dimensions](scaled-cartesian-hermite-products.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Partial derivative](../../../function-spaces/sobolev-embedding-theorem/partial-deriv.md)
- [Hilbert space](../../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Proof depends on


- [Density of polynomial multiples of a Gaussian in Euclidean space](density-of-polynomial-gaussians-in-euclidean-space.md)
- [Finite span of the unit-width Hermite–Gaussian factors](finite-span-of-hermite-gaussian-factors.md)
- [Energy of a one-dimensional Hermite factor](energy-of-each-hermite-factor.md)
- [Orthonormality of harmonic oscillator eigenstates](../../../../Physics/quantum-mechanics/harmonic-oscillator-eigenstates/eigenstates-orthonormal-of-one-dim.md)
- [Completed Tensor Product](../../hilbert-tensor-products/completed-tensor-product.md)
- [Orthonormal basis of a completed Hilbert tensor product](orthonormal-basis-of-tensor-product.md)
- [Identifying the tensor product of two L² spaces with product-measure L²](tensor-product-of-l2-spaces.md)

## Expansion

The remaining step is the one-dimensional change of width: use the unitary dilation $U(s)$ from §10.2, (10.8), p. 259, at $s=-\tfrac12\log\omega$ to carry the unit-width Hermite factors to the normalized factors in (8.43). This argument is separate from §8.3, which does not give the dilation step. Once the one-dimensional basis has been transported, apply the tensor-product basis lemma and the product-measure identification twice to obtain the Cartesian basis. The Cartesian eigenfunctions and spectrum are recorded in §8.3, Theorem 8.5, (8.45)–(8.46), p. 213.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=225), 2nd ed., AMS Graduate Studies in Mathematics 157, §8.3, pp. 212–213, (8.35), (8.39), (8.43)–(8.46), Theorem 8.5; §8.2, pp. 210–211, Lemma 8.3; §8.1, p. 207, Cartesian products of one-dimensional bases.

## Related topics

- [Unitarity of the Bargmann transform](../../../harmonic-analysis/time-frequency-representations/bargmann-transform-unitarity.md)
