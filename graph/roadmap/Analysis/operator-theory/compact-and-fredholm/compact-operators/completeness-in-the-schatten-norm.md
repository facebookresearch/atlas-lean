# Completeness in the Schatten norm

Let $H$ be a separable complex Hilbert space and let $1\le p<\infty$. For a compact operator $K:H\to H$, write $s_j(K)$ for its nonzero singular values, counted with multiplicity: they are the square roots of the positive eigenvalues of $K^*K$. Define

$$\mathcal J_p(H)=\left\{K\text{ compact}:\sum_j s_j(K)^p<\infty\right\},\qquad \|K\|_p=\left(\sum_j s_j(K)^p\right)^{1/p}.$$

This is a Banach space. In particular, every sequence Cauchy in $\|\cdot\|_p$ has a limit in $\mathcal J_p(H)$ in that same norm, not just in operator norm.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): the class consists of endomorphisms of the given complete inner product space.
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): $H$ has a countable dense subset.
- [Compact endomorphism ideal](../calkin/compact-endomorphism-ideal.md): the ambient class of compact operators on $H$.
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): the singular values are formed using the Hilbert adjoint, even when the compact operator is not self-adjoint.
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md): completeness refers to the metric induced by the Schatten norm.

## Proof depends on

- [Testing the Schatten norm with two orthonormal families](../../eigenvalue-inequalities/testing-the-schatten-norm-with-two-orthonormal-families.md): for a Cauchy sequence $(K_n)$ in $\mathcal J_p(H)$, (6.25) bounds the $\ell^p$ norm of the paired coefficients of $K_n-K_m$ by $\|K_n-K_m\|_p$ for every choice of two finite orthonormal families of equal size.
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md): the coefficient lists use counting measure.
- [The bounded operators into a Banach space form a Banach space](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/bounded-operators-into-a-banach-space-form-a-banach-space.md): the ambient space of bounded operators on $H$ is complete in operator norm.
- [Compact operators as a closed star ideal](../calkin/compact-endomorphism-closed-star-ideal.md): compactness is preserved under operator-norm limits.
- [Uniform convergence of operators implies strong convergence](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/uniform-convergence-of-operators-implies-strong-convergence.md): each finite test uses only the images of finitely many fixed vectors.
- [Spectral theorem for compact normal operators](../../spectral-theory/compact-normal-hilbert-basis.md): for any compact $K$, the singular-vector tests use eigenvectors of $K^*K$ with positive eigenvalues, without assuming $K\in\mathcal J_p(H)$.
- [The supremum of initial partial sums](../../../../Topology/infinite-sums/extended-nonnegative-series-as-suprema-of-partia/the-supremum-of-initial-partial-sums.md): the series $\sum_j s_j(K)^p$ is the supremum of the partial sums obtained from finite singular-vector pairs, before taking the $p$th root.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=178), AMS Graduate Studies in Mathematics 157 (2014), §6.3, Lemma 6.12 (Banach-space assertion), pp. 166–167. The class, its norm and domination of the operator norm are (6.21)–(6.23), p. 165. The proof uses the paired coefficient formula (6.25) on p. 166 and passes to the operator-norm limit in each finite test on p. 167. See also §6.2, Theorem 6.7, (6.7), p. 161, for the singular-vector pairs; §0.5, Theorem 0.30, p. 29, for operator-norm completeness; and §0.6, Theorem 0.33, (0.73), pp. 32–33, for Minkowski’s inequality.
