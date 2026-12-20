# Limit of each eigenvalue under an increasing boundary penalty

Let $\Omega\subset\mathbb R^d$ be a bounded smooth domain, $d\ge1$. Keep the Dirichlet portion $D\subseteq\partial\Omega$ fixed as in the [mixed energy form](energy-form-for-mixed-dirichlet-and-robin-data.md): it is surface-measurable and its relative boundary has surface measure zero. Write $\lambda_k(\alpha,D)$ for the $k$-th eigenvalue of $-\Delta$ with zero trace on $D$ and constant real Robin parameter $\alpha$ on its complement in $\partial\Omega$. The boundary term in the form has sign $+\alpha$. Write $\lambda_{D,k}(\Omega)$ for the $k$-th eigenvalue of $-\Delta$ with zero trace on the **entire** boundary.

With both spectra in nondecreasing order, counting multiplicity from one, the limit attributed to Ivrii is, for each fixed integer $k\ge1$,

$$
\lim_{\alpha\to+\infty}\lambda_k(\alpha,D)=\lambda_{D,k}(\Omega).
$$

No simplicity hypothesis is part of the claim. The boundary convention includes $D=\varnothing$ (Robin data everywhere) and $D=\partial\Omega$ (no Robin term).

## Depends on

- [Energy form for mixed Dirichlet and Robin data](energy-form-for-mixed-dirichlet-and-robin-data.md)
- [Mixed Laplacian eigenvalues by trial spaces](mixed-laplacian-eigenvalues-by-trial-spaces.md)
- [Sobolev space $H^1_0(U)$](../../weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Proof depends on

- [Eigenvalue comparison under a larger Robin parameter](eigenvalue-comparison-under-a-larger-robin-parameter.md)
- [Eigenvalue comparison under a larger Dirichlet part](eigenvalue-comparison-under-a-larger-dirichlet-part.md): the full Dirichlet upper bound.
- [Mixed Laplacian eigenvalues by trial spaces](mixed-laplacian-eigenvalues-by-trial-spaces.md): both the mixed and full Dirichlet problems.
- [Completeness of Sobolev spaces on open domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md)
- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md)
- [Sobolev trace theorem on bounded C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md)
- [A common subsequence for the first Robin modes](common-subsequence-for-the-first-robin-modes.md)
- [Nonzero pairwise orthogonal vectors are linearly independent](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/orthogonal-set-nonzero-linearly-independent.md)
- [Dimension of a finite-dimensional vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)
- [Orthogonal vectors summing to a unit vector](../../../../hilbert-spaces/vector-identities-and-inequalities/pythagoras-for-finitely-many-pairwise-orthogonal/sum-norm-sq-eq-one-of-norm-sum-eq-one.md)
- [Dirichlet energy on the span of the limiting modes](dirichlet-energy-on-the-span-of-the-limiting-modes.md)
- [Convergence criterion for monotone real sequences](../../../../sequences-and-series/limits-of-real-sequences/monotone-convergence.md)
- [Limits along subsequences](../../../../sequences-and-series/limits-of-real-sequences/subsequence-convergence.md)
- [Squeeze theorem](../../../../sequences-and-series/limits-of-real-sequences/squeeze.md)

## Expansion

The fixed-index step needs a $k$-dimensional Dirichlet trial space, not a single limiting eigenfunction. Complete the two mode-family targets and link the comparison on the entire volume unit sphere of the limiting span. Account for the limit over all real penalties, not just the subsequence used for compactness.

## Sources

- [Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, 7 June 2021 snapshot (§13.1.3, Theorem 13.1.6(iii), p. 362)][ivrii2021pde] (not read; unverified). The credit is for the fixed-index limit, not the simultaneous trial-space argument.

[ivrii2021pde]: https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=372
