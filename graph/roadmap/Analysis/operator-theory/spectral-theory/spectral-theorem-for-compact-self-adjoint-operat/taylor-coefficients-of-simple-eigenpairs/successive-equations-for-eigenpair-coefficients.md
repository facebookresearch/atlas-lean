# Successive equations for eigenpair coefficients

For Taylor data of a simple nonzero eigenpair of a compact self-adjoint family, let $n\ge1$. Once the operator coefficients through order $n$ and the eigenpair coefficients of orders less than $n$ are known, the order-$n$ equation has the form

$$
(A_0-\lambda_0 I)x_n=\lambda_n x_0+r_n,
$$

where the known forcing term is $r_n=\sum_{j=1}^{n-1}\lambda_jx_{n-j}-\sum_{j=1}^{n}A_jx_{n-j}$. This notation uses no order-$n$ eigenpair coefficient. Requiring $\lambda_n x_0+r_n$ to be orthogonal to $x_0$ determines $\lambda_n$. The resulting equation determines $x_n$ up to addition of a scalar multiple of $x_0$.

## Depends on

- [Taylor data for a simple eigenpair](taylor-data-for-a-simple-eigenpair.md)
- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)

## Proof depends on

- [A self-adjoint element of a unital C*-algebra has real spectrum](../../../../operator-algebras/banach-algebras-and-functional-calculus/spectra-of-elements-in-c-algebras/cstar-hermitian-real-spectrum.md): the nonzero eigenvalue of the self-adjoint constant term is real.
- [Riesz–Schauder theorem on a Hilbert space, adjoint form](../../../compact-and-fredholm/riesz-schauder-theory/range-eq-orthogonal-ker-smul-one-sub-adj.md)

## Expansion

Attach order-by-order coefficient comparison in (9.27) using the convergent expansions (9.28)–(9.29), giving (9.32) in §9.6, pp. 236–237.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 9](https://www.math.ucdavis.edu/~hunter/book/ch9.pdf#page=23), World Scientific, §9.6, pp. 236–237, Theorem 9.26, (9.27)–(9.32), and the discussion of solvability and normalization immediately after (9.32).

## Related topics

- [Second-order eigenvector correction](../../../../../Chemistry/quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/pert-v2.md)
