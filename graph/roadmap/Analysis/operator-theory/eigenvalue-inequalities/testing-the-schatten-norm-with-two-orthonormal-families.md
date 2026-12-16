# Testing the Schatten norm with two orthonormal families

Let $1\le p<\infty$ and let $K$ be a compact operator on a separable complex Hilbert space $H$ whose singular values $s_k$ satisfy $\sum_k s_k^p<\infty$. Here the nonzero $s_k$ are the positive square roots of the nonzero eigenvalues of $K^*K$, counted with multiplicity. The Schatten norm $\|K\|_p=(\sum_k s_k^p)^{1/p}$ satisfies

$$\|K\|_p=\sup_{(v_j),(w_j)}\left(\sum_j |\langle w_j,Kv_j\rangle|^p\right)^{1/p}.$$

The two orthonormal families have the same index set but may be chosen independently; they need not be bases. Using all paired right and left singular vectors gives equality when countable families are allowed.

## Depends on

- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): orthonormality means each family has Gram matrix equal to the identity; there is no orthogonality requirement between one family and the other.
- [Adjoint of a bounded operator between Hilbert spaces](../bounded-operators/operators-on-hilbert-space/adjoints-of-bounded-operators/hilbert-adjoint-operator.md): the adjoint in the definition of the singular values is taken with the Hilbert inner product.

## Proof depends on

- [Spectral theorem for compact normal operators](../spectral-theory/compact-normal-hilbert-basis.md)
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=178), AMS Graduate Studies in Mathematics 157 (2014), §6.3, Lemma 6.12, coefficient formula (6.25) and its proof, p. 166. Singular values and singular systems: §6.2, Theorem 6.7, (6.7), p. 161; Schatten norm and membership: (6.21)–(6.22), p. 165.
