# Robin penalties and the Dirichlet limit

Let $\Omega\subset\mathbb R^d$ be a bounded smooth domain, $d\ge1$. Fix a surface-measurable Dirichlet part $D\subseteq\partial\Omega$ whose relative boundary has surface measure zero. Write $R=\partial\Omega\setminus D$. The mixed eigenvalues $\lambda_k(\alpha,D)$ are those of $-\Delta$ with zero Sobolev trace on $D$ and constant real Robin parameter $\alpha$ on $R$, with boundary term $+\alpha\int_R |Tu|^2\,dS$ for trace $Tu$.

The fixed-index limit attributed to Ivrii is, for every integer $k\ge1$,

$$
\lim_{\alpha\to+\infty}\lambda_k(\alpha,D)=\lambda_{D,k}(\Omega).
$$

Here $\lambda_{D,k}(\Omega)$ is the $k$-th eigenvalue of $-\Delta$ with zero trace on the **entire** boundary, not just on $D$. Both lists start at one and count eigenvalues in nondecreasing order with multiplicity. No simplicity assumption is needed. It includes $D=\varnothing$ (Robin data everywhere) and $D=\partial\Omega$ (no Robin term).

- [Energy form for mixed Dirichlet and Robin data](energy-form-for-mixed-dirichlet-and-robin-data.md)
- [Mixed Laplacian eigenvalues by trial spaces](mixed-laplacian-eigenvalues-by-trial-spaces.md)
- [Eigenvalue comparison under a larger Robin parameter](eigenvalue-comparison-under-a-larger-robin-parameter.md)
- [Eigenvalue comparison under a larger Dirichlet part](eigenvalue-comparison-under-a-larger-dirichlet-part.md)
- [Successive constrained minima for mixed Laplacian eigenvalues](successive-constrained-minima-for-mixed-laplacian-eigenvalues.md)
- [Maximum energy on the first mixed Laplacian eigenfunction span](maximum-energy-on-the-first-mixed-laplacian-eigenfunction-span.md)
- [A common subsequence for the first Robin modes](common-subsequence-for-the-first-robin-modes.md)
- [Mixed energy on the span of orthonormal eigenfunctions](mixed-energy-on-the-span-of-orthonormal-eigenfunctions.md)
- [Lower semicontinuity of the Dirichlet energy along linear combinations](lower-semicontinuity-of-the-energy-along-linear-combinations.md)
- [Dirichlet energy on the span of the limiting modes](dirichlet-energy-on-the-span-of-the-limiting-modes.md)

## Related topics

The real-parameter limit also uses the [convergence criterion for monotone real sequences](../../../../sequences-and-series/limits-of-real-sequences/monotone-convergence.md), [limits along subsequences](../../../../sequences-and-series/limits-of-real-sequences/subsequence-convergence.md) and the [squeeze theorem](../../../../sequences-and-series/limits-of-real-sequences/squeeze.md).

## Sources

- Fixed-index limit: [Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, 7 June 2021 snapshot (§13.1.3, Theorem 13.1.6(iii), p. 362)][ivrii2021pde] (not read; unverified).
- Background on compactness and trial spaces: [Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, 7 June 2021 snapshot (Theorem 13.1.3, p. 360, and (13.1.8), p. 361)][ivrii2021pde] (not read; unverified). The two results about a common subsequence and its limiting span are not attributed to these passages.

[ivrii2021pde]: https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=372
