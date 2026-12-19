# Limit of each eigenvalue under an increasing boundary penalty

Let $\Omega$ be bounded and smooth and keep the Dirichlet portion $D$ fixed. Impose a constant Robin parameter $\alpha$ on the rest of the boundary. For every fixed $k\ge1$,

$$\lim_{\alpha\to+\infty}\lambda_k(\alpha,D)=\lambda_{D,k}(\Omega),$$

where $\lambda_{D,k}(\Omega)$ is the $k$-th eigenvalue of the Laplacian with negative sign and zero trace on the **entire** boundary, and the left-hand eigenvalue belongs to the mixed Laplacian with zero trace on $D$. Both sequences of eigenvalues use the same ordering with multiplicity; no simplicity hypothesis is required.

## Depends on

- [Energy form for mixed Dirichlet and Robin data](energy-form-for-mixed-dirichlet-and-robin-data.md)
- [Sobolev space $H^1_0(U)$](../../weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Proof depends on

- [Eigenvalue comparison under a larger Robin parameter](eigenvalue-comparison-under-a-larger-robin-parameter.md)
- [Eigenvalue comparison under a larger Dirichlet part](eigenvalue-comparison-under-a-larger-dirichlet-part.md): imposing Dirichlet data on the whole boundary gives a common upper bound.
- [Mixed Laplacian eigenvalues by trial spaces](mixed-laplacian-eigenvalues-by-trial-spaces.md)
- [Completeness of Sobolev spaces on open domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md)
- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md): strong convergence in the volume norm preserves orthonormality of a finite family of limiting modes.
- [Sobolev trace theorem on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): the bounded trace operator identifies the weak limit of the traces; the penalty forces those traces to zero on the Robin portion.
- [Boundary trace bound for a normalized Robin eigenmode](boundary-trace-bound-for-a-normalized-robin-eigenmode.md)
- [Zero-trace subsequence for a fixed Robin eigenmode](zero-trace-subsequence-for-a-fixed-robin-eigenmode.md): successive applications to the first $k$ modes give a common subsequence.

## Expansion

The boundary trace estimate and single-mode compactness lemma give a normalized zero-trace limit along a subsequence of any given sequence of positive Robin parameters tending to infinity. Applying the lemma successively to the first $k$ modes of an $L^2(\Omega)$-orthonormal eigenfamily gives a common subsequence; strong $L^2(\Omega)$ convergence preserves orthonormality. It remains to show that every nonzero vector in the limiting span has Dirichlet Rayleigh quotient at most $\lim_{\alpha\to+\infty}\lambda_k(\alpha,D)$. Ivrii’s single-mode argument on p. 362 does not give this trial-space bound.

## Sources

- Victor Ivrii, [*Partial Differential Equations*, §13.1.3, Theorem 13.1.6(iii), p. 362](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=372), University of Toronto APM346, 7 June 2021 snapshot, for the limit at each index as the constant Robin coefficient tends to positive infinity. The proof sketches the trace bound and extraction of a single mode; the simultaneous trial-space argument above is not given there. See Theorem 13.1.3, p. 360, for compactness in volume and on the boundary, and (13.1.8), p. 361, for the trial-space comparison.
