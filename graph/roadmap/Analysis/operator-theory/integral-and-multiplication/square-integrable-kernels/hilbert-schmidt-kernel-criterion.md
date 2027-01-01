# Hilbert–Schmidt kernel criterion on a separable $L^2$ space

Let $(X,\mu)$ be a σ-finite measure space for which $H=L^2(X,\mu;\mathbb C)$ is separable. Let $T:H\to H$ be a bounded linear operator. Here *Hilbert–Schmidt* means that $T$ is compact and its positive singular values $s_j(T)$ have finite sum of squares. These are the square roots of the positive eigenvalues of $T^*T$, repeated according to multiplicity. The list is empty for the zero operator.

Then $T$ is Hilbert–Schmidt if and only if there exists $K\in L^2(X\times X,\mu\otimes\mu;\mathbb C)$ such that for each $f\in H$,

$$
(Tf)(x)=\int_X K(x,y)f(y)\,d\mu(y)\qquad\text{for }\mu\text{-almost every }x.
$$

In this case $K$ is unique up to a product null set and for every orthonormal basis $(e_i)_{i\in I}$ of $H$,

$$
\|T\|_{\mathrm{HS}}^2=\sum_j s_j(T)^2
=\sum_{i\in I}\|Te_i\|_2^2
=\int_{X\times X}|K(x,y)|^2\,d(\mu\otimes\mu)(x,y).
$$

## Depends on

- [σ-finite measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bounded linear operator and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Eigenspace of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md): multiplicity is the dimension of the eigenspace of $T^*T$.
- [Compact endomorphisms](../../compact-and-fredholm/calkin/compact-endomorphism-ideal.md)
- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md): the integral representation means $T=T_K$.

## Proof depends on

- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md): compactness, the basis sum, uniqueness, and continuity from kernel norm to operator norm.
- [Compact operators as a closed star ideal](../../compact-and-fredholm/calkin/compact-endomorphism-closed-star-ideal.md): compactness of $T^*T$ for compact $T$.
- [Spectral theorem for compact normal operators](../../spectral-theory/compact-normal-hilbert-basis.md): the eigenbasis of $T^*T$ supplies the right singular vectors for the finite-rank truncations.
- [An orthonormal family in a separable space is countable](../../../hilbert-spaces/separable-hilbert-spaces/countable-of-orthonormal.md)
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): inner products of the separated terms in the truncated kernels.
- [Completeness of $L^p$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md): the limit of the truncated kernels in the product $L^2$ norm.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=175), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §6.2, Theorem 6.7, (6.7), p. 161; §6.3, (6.11)–(6.15), Lemma 6.10, (6.16)–(6.17), and Lemma 6.11, (6.18)–(6.20), pp. 163–165. The criterion is stated here for σ-finite measures and separable $L^2$; (6.13) determines the kernel coefficients from the operator.
