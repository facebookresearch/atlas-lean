# A common subsequence for the first Robin modes

Let $\Omega\subset\mathbb R^d$ be a bounded smooth domain, $d\ge1$. Fix a surface-measurable Dirichlet part $D\subseteq\partial\Omega$ whose relative boundary has surface measure zero, and put $R=\partial\Omega\setminus D$. Let $\alpha_n>0$ be constant Robin parameters on $R$ with $\alpha_n\to+\infty$, and fix an integer $k\ge1$.

For each $n$, choose real eigenfunctions $u_{n,1},\ldots,u_{n,k}$ of $-\Delta$ for the mixed energy form $Q_{\alpha_n,D}$, with zero trace on $D$ and boundary term $+\alpha_n\int_R |Tu|^2\,dS$ for trace $Tu$. Take the first $k$ eigenvalues in nondecreasing order with multiplicity, starting at one, and take the functions orthonormal in $L^2(\Omega)$. The choice within a repeated eigenvalue may vary with $n$.

There is **one** strictly increasing sequence of indices $n_j$ and an $L^2(\Omega)$-orthonormal family $v_1,\ldots,v_k$ in $H^1_0(\Omega)$ such that, for every $1\le i\le k$,

$$
u_{n_j,i}\rightharpoonup v_i\quad\text{in }H^1(\Omega),\qquad
\|u_{n_j,i}-v_i\|_{L^2(\Omega)}\longrightarrow 0.
$$

Weak convergence means convergence under every continuous linear functional. The trace of every $v_i$ vanishes almost everywhere on both $D$ and $R$ for surface measure.

## Depends on

- [Energy form for mixed Dirichlet and Robin data](energy-form-for-mixed-dirichlet-and-robin-data.md)
- [Mixed Laplacian eigenvalues by trial spaces](mixed-laplacian-eigenvalues-by-trial-spaces.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Sobolev space $H^1(U)$](../../weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Sobolev space $H^1_0(U)$](../../weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev trace theorem](../../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md)

## Proof depends on

- [Eigenvalue comparison under a larger Dirichlet part](eigenvalue-comparison-under-a-larger-dirichlet-part.md)
- [Completeness of Sobolev spaces on open domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md)
- [Rellich–Kondrachov compactness on bounded $C^1$ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md)
- [Sobolev trace theorem](../../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md)
- [Bounded operators preserve weak convergence](../../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/tendsto-apply-of-forall-tendsto.md)
- [Trace characterization of the zero-boundary Sobolev space](../../../../function-spaces/sobolev-spaces-and-variational-foundations/trace-characterization-of-zero-boundary-sobolev.md)
- [Cauchy–Schwarz inequality](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

Separate the uniform energy and trace estimates for normalized modes from the simultaneous compactness statement. Include preservation of every pairwise volume inner product and identification of the limiting trace on the entire boundary.

## Sources

- The simultaneous extraction and the conclusions about the limits are derived here. For the mixed boundary conventions only: [Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, 7 June 2021 snapshot (§13.1.1, (13.1.1)–(13.1.5), p. 359)][ivrii2021pde] (not read; unverified).

[ivrii2021pde]: https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=372
