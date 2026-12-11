# Expansion of a real symmetric square-integrable kernel

Let $\Omega$ be a nonempty open subset of $\mathbb R^d$, $d\ge1$, with Lebesgue measure. Let $k\in L^2(\Omega\times\Omega;\mathbb R)$ be symmetric almost everywhere. On real $L^2(\Omega)$ define $Kf(x)=\int_\Omega k(x,y)f(y)\,dy$ for almost every $x$. There is an orthonormal basis of real eigenfunctions $e_n$ of $K$: their pairwise inner products are $\delta_{mn}$ and their linear span is dense. Writing $Ke_n=\lambda_n e_n$, the corresponding kernel expansion satisfies

$$
\lim_{N\to\infty}\int_{\Omega\times\Omega}\left|k(x,y)-\sum_{n=1}^{N}\lambda_n e_n(x)e_n(y)\right|^2\,dx\,dy=0.
$$

The convergence is in the product-space norm, not a claim about the values of the series at individual pairs.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/bounded-linear-operator.md)

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): swap the two integrations in the inner product; $k(x,y)h(x)f(y)$ is integrable by Cauchy–Schwarz on the product. Symmetry of the real kernel gives self-adjointness.
- [Operators determined by square-integrable kernels](../operators-and-kernel-norms.md): the integral operator is compact, and its squared Hilbert–Schmidt norm is the product integral of the squared kernel. The complex-space norm identity applies by extending a real operator complex-linearly; a real orthonormal basis remains a basis after complexification.
- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../../../spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md): choose real orthonormal bases in the mutually orthogonal eigenspaces, including the null space. Together they span the Hilbert space densely.
- [A separable Hilbert space admits a countable Hilbert basis](../../../../hilbert-spaces/separable-hilbert-spaces/exists-countable-hilbert-basis.md): each closed eigenspace in this separable Hilbert space admits a real Hilbert basis.
- [An orthonormal family in a separable space is countable](../../../../hilbert-spaces/separable-hilbert-spaces/countable-of-orthonormal.md): their union is orthonormal, hence countable in the separable Euclidean Lebesgue space.
- [Proj eq sum rank One](../../../../not-yet-classified/basis-approximation/proj-eq-sum-rank-one.md): the finite kernel sum acts by $\lambda_n$ on the first $N$ basis vectors and by zero on the others. The kernel norm identity for the difference therefore gives squared error $\sum_{n>N}|\lambda_n|^2$, the tail of the convergent Hilbert–Schmidt sum.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 9](https://www.math.ucdavis.edu/~hunter/book/ch9.pdf#page=17), §9.4, Example 9.23, (9.19) and the expansion continuing on printed pp. 231–232; Definition 9.20, (9.17)–(9.18), p. 230.
