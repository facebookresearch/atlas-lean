# Dirichlet energy on the span of the limiting modes

Let $\Omega\subset\mathbb R^d$ be a bounded smooth domain, $d\ge1$. Fix a surface-measurable Dirichlet part $D\subseteq\partial\Omega$ whose relative boundary has surface measure zero. Let the constant Robin parameters $\alpha_n>0$ on $\partial\Omega\setminus D$ tend to $+\infty$. Write $Q_{\alpha_n,D}$ for the mixed energy form with zero trace on $D$ and positive boundary penalty, and $\lambda_i(\alpha_n,D)$ for its eigenvalues in nondecreasing order with multiplicity, starting at one.

Fix an integer $k\ge1$. For each $n$ take real eigenfunctions $u_{n,i}$ for the first $k$ eigenvalues, orthonormal in $L^2(\Omega)$. Take any [common subsequence](common-subsequence-for-the-first-robin-modes.md) $n_j$ along which these modes converge weakly in $H^1(\Omega)$ and strongly in $L^2(\Omega)$ to an $L^2(\Omega)$-orthonormal family $v_1,\ldots,v_k$ in $H^1_0(\Omega)$.

For $c=(c_1,\ldots,c_k)\in\mathbb R^k$ write $|c|^2=\sum_{i=1}^k c_i^2$, $U_j c=\sum_{i=1}^k c_i u_{n_j,i}$ and $Vc=\sum_{i=1}^k c_i v_i$. For $w\in H^1(\Omega)$ with weak gradient $\nabla w$, set

$$
E(w)=\int_\Omega |\nabla w|^2\,dx,\qquad
L=\liminf_{j\to\infty}\lambda_k(\alpha_{n_j},D).
$$

On this same subsequence, for **every** $c\in\mathbb R^k$,

$$
E(Vc)\le \liminf_{j\to\infty} Q_{\alpha_{n_j},D}(U_jc)\le L |c|^2.
$$

The upper bound for the limiting energy is sharp:

$$
\max_{|c|=1} E(Vc)=L=\lambda_{D,k}(\Omega),
$$

where $\lambda_{D,k}(\Omega)$ is the $k$-th eigenvalue of $-\Delta$ with zero trace on the entire boundary, in the same ordering. Neither simplicity of the eigenvalues nor uniqueness of a minimizing trial space is assumed.

## Depends on

- [A common subsequence for the first Robin modes](common-subsequence-for-the-first-robin-modes.md)
- [Energy form for mixed Dirichlet and Robin data](energy-form-for-mixed-dirichlet-and-robin-data.md)
- [Mixed Laplacian eigenvalues by trial spaces](mixed-laplacian-eigenvalues-by-trial-spaces.md)
- [Sobolev space $H^1_0(U)$](../../weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Dirichlet form of a gradient operator](../../weak-solutions-of-elliptic-equations/gradient-form.md)
- [Limit inferior of a bounded real sequence](../../../../sequences-and-series/limits-of-real-sequences/limsup-liminf.md)

## Proof depends on

- [Mixed energy on the span of orthonormal eigenfunctions](mixed-energy-on-the-span-of-orthonormal-eigenfunctions.md), the diagonalization of the mixed form, repeated eigenvalues included
- [Lower semicontinuity of the Dirichlet energy along linear combinations](lower-semicontinuity-of-the-energy-along-linear-combinations.md)
- [Mixed Laplacian eigenvalues by trial spaces](mixed-laplacian-eigenvalues-by-trial-spaces.md)
- [Bounded operators preserve weak convergence](../../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/tendsto-apply-of-forall-tendsto.md)
- [Weak lower semicontinuity of the norm](../../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md)
- [Eigenvalue comparison under a larger Dirichlet part](eigenvalue-comparison-under-a-larger-dirichlet-part.md)
- [Existence of the limit inferior for bounded sequences](../../../../sequences-and-series/limits-of-real-sequences/limsup-liminf-existence.md)
- [Nonzero pairwise orthogonal vectors are linearly independent](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/orthogonal-set-nonzero-linearly-independent.md)
- [Dimension of a finite-dimensional vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)
- [Orthogonal vectors summing to a unit vector](../../../../hilbert-spaces/vector-identities-and-inequalities/pythagoras-for-finitely-many-pairwise-orthogonal/sum-norm-sq-eq-one-of-norm-sum-eq-one.md)
- [Heine–Borel theorem](../../../../../Topology/metric-spaces/heine-borel.md)
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Expansion

The diagonalization of the mixed form, including repeated eigenvalues, and the lower semicontinuity for linear combinations have pages of their own, listed above; the sharpness for the entire limiting trial space follows from the trial-space characterization. No further steps need pages.

## Sources

- The bound for all coefficients and its sharpness are derived here. For the trial-space convention only: [Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, 7 June 2021 snapshot ((13.1.8), p. 361)][ivrii2021pde] (not read; unverified).

[ivrii2021pde]: https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=372
