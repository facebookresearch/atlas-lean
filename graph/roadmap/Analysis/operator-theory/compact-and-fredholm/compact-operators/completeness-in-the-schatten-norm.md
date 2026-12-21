# Completeness in the Schatten norm

Let $H$ be a separable complex Hilbert space and let $1\le p<\infty$. For a compact operator $K:H\to H$, write $s_j(K)$ for its nonzero singular values, counted with multiplicity: they are the square roots of the positive eigenvalues of $K^*K$. Define

$$\mathcal J_p(H)=\left\{K\text{ compact}:\sum_j s_j(K)^p<\infty\right\},\qquad \|K\|_p=\left(\sum_j s_j(K)^p\right)^{1/p}.$$

This is a Banach space. In particular, every sequence Cauchy in $\|\cdot\|_p$ has a limit in $\mathcal J_p(H)$ in that same norm, not just in operator norm.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): the class consists of endomorphisms of the given complete inner product space.
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): the singular values are formed using the Hilbert adjoint, even when the compact operator is not self-adjoint.

## Proof depends on

- [Compact operators as a closed star ideal](../calkin/compact-endomorphism-closed-star-ideal.md): since the operator norm is at most the Schatten norm, the Cauchy sequence has an operator-norm limit. Closedness of the compact operators keeps that limit compact.
- [Spectral theorem for compact normal operators](../../spectral-theory/compact-normal-hilbert-basis.md): apply the theorem to the positive compact operator $K^*K$ to choose finite right singular families for the limit or for its difference from a fixed term. Pairing them with the corresponding left singular vectors reads off partial sums of the singular values to the power $p$.
- [Testing the Schatten norm with two orthonormal families](../../eigenvalue-inequalities/testing-the-schatten-norm-with-two-orthonormal-families.md): the supremum over paired orthonormal families, used in the Expansion step.

## Expansion

Attach the paired-orthonormal characterization (6.25) of the Schatten norm as a supremum over pairs of orthonormal sets, proved in Lemma 6.12, p. 166.

- Prove that for $1 \le p < \infty$ and $K \in \mathcal J_p(H)$, $\|K\|_p = \sup\bigl\{\bigl(\sum_j |\langle \psi_j, K\varphi_j \rangle|^p\bigr)^{1/p} : \{\psi_j\}, \{\varphi_j\} \text{ orthonormal sets}\bigr\}$ ([Testing the Schatten norm with two orthonormal families](../../eigenvalue-inequalities/testing-the-schatten-norm-with-two-orthonormal-families.md)).
## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=178), AMS Graduate Studies in Mathematics 157 (2014), §6.3, Lemma 6.12 (Banach-space assertion), pp. 166–167. The class, its norm and domination of the operator norm are (6.21)–(6.23), p. 165. The proof uses the paired coefficient formula (6.25) and passes to the operator-norm limit in each finite test on p. 167.
