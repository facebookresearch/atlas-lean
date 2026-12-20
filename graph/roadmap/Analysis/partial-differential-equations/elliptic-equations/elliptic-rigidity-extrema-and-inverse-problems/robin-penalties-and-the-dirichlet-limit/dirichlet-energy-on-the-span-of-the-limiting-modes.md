# Dirichlet energy on the span of the limiting modes

Take the [common subsequence for the first Robin modes](common-subsequence-for-the-first-robin-modes.md) on a bounded smooth domain $\Omega\subset\mathbb R^d$, $d\ge1$, with fixed Dirichlet part $D$ and constant penalties $\alpha_{n_j}\to+\infty$. Write $u_{n_j,i}$ for the volume-orthonormal mixed modes and $v_i\in H^1_0(\Omega)$ for their weak $H^1$ and strong $L^2$ limits, $1\le i\le k$. Here $k\ge1$ is fixed and the eigenvalues $\lambda_i(\alpha_{n_j},D)$ count multiplicity starting at one.

For **every** $c=(c_1,\ldots,c_k)\in\mathbb R^k$, set $w_j=\sum_{i=1}^k c_i u_{n_j,i}$ and $w=\sum_{i=1}^k c_i v_i$. The target is the following bound on the same subsequence for all $c$:

$$
\int_\Omega |\nabla w|^2\,dx
\le \liminf_{j\to\infty} Q_{\alpha_{n_j},D}(w_j)
\le \left(\liminf_{j\to\infty}\lambda_k(\alpha_{n_j},D)\right)\sum_{i=1}^k c_i^2.
$$

## Depends on

- [A common subsequence for the first Robin modes](common-subsequence-for-the-first-robin-modes.md): the input includes orthonormality of the limits in the volume inner product.
- [Energy form for mixed Dirichlet and Robin data](energy-form-for-mixed-dirichlet-and-robin-data.md)
- [Mixed Laplacian eigenvalues by trial spaces](mixed-laplacian-eigenvalues-by-trial-spaces.md)
- [Dirichlet form of a gradient operator](../../weak-solutions-of-elliptic-equations/gradient-form.md)
- [Limit inferior of a bounded real sequence](../../../../sequences-and-series/limits-of-real-sequences/limsup-liminf.md)

## Proof depends on

- [Mixed Laplacian eigenvalues by trial spaces](mixed-laplacian-eigenvalues-by-trial-spaces.md): use the first $k$ orthonormal eigenfunctions from the successive constrained minima, not arbitrary trial vectors.
- [Bounded operators preserve weak convergence](../../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/tendsto-apply-of-forall-tendsto.md): use the weak gradient from $H^1(\Omega)$ to $L^2(\Omega;\mathbb R^d)$.
- [Weak lower semicontinuity of the norm](../../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md)
- [Eigenvalue comparison under a larger Dirichlet part](eigenvalue-comparison-under-a-larger-dirichlet-part.md): the full Dirichlet comparison bounds the eigenvalues above.
- [Existence of the limit inferior for bounded sequences](../../../../sequences-and-series/limits-of-real-sequences/limsup-liminf-existence.md)

## Expansion

Attach the weak eigenvalue equations for the mixed form and the diagonalization of that form on the first $k$ orthonormal modes, including pairs with equal eigenvalues. Separate this finite-dimensional bound from lower semicontinuity for the gradients of the sums. Neither target may require a subsequence depending on $c$.

## Sources

- Background for the trial-space comparison: [Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, 7 June 2021 snapshot ((13.1.8), p. 361)][ivrii2021pde] (not read; unverified). The bound for all limiting combinations is an expansion target, not a claim about what this formula proves.

[ivrii2021pde]: https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=372
