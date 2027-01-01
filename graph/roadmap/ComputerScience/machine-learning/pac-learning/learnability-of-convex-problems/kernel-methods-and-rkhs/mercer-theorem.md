# Mercer's theorem

A continuous positive semidefinite kernel on a compact metric space with a finite measure of full support expands as $\sum_i \lambda_i \phi_i(x)\phi_i(y)$ in the eigenfunctions of its integral operator, with absolute and uniform convergence.

Let $X$ be a compact metric space, $\mu$ a finite Borel measure on $X$ with full support, and $K : X \times X \to \mathbb{R}$ continuous, symmetric and positive semidefinite. Let $T_K : L^2(\mu) \to L^2(\mu)$, $(T_Kg)(x) = \int_X K(x, y)g(y)\,d\mu(y)$.

**Theorem (Mercer).** $T_K$ is a compact, self-adjoint, positive operator. Let $(\lambda_j)_{j \in J}$, with $J \subseteq \mathbb{N}$ finite or countable (possibly empty), be its positive eigenvalues listed in nonincreasing order with multiplicity. Then the corresponding eigenfunctions $\phi_j$ can be chosen continuous and orthonormal in $L^2(\mu)$, and

$$
K(x, y) = \sum_{j \in J}\lambda_j\,\phi_j(x)\,\phi_j(y) \quad \text{for all } x, y \in X,
$$

where the series (an empty sum when $K = 0$, a finite sum when $T_K$ has finite rank) converges absolutely and uniformly on $X \times X$. Moreover $\sum_j\lambda_j = \int_X K(x,x)\,d\mu(x) < \infty$, and the reproducing kernel Hilbert space of $K$ is $\mathcal{H}_K = \{\sum_j a_j\phi_j : \sum_j a_j^2/\lambda_j < \infty\}$ with norm $\big\|\sum_j a_j\phi_j\big\|_{\mathcal{H}_K}^2 = \sum_j a_j^2/\lambda_j$.

## Expansion

Compactness and self-adjointness of $T_K$ follow from continuity of $K$ on the compact square; the spectral theorem for compact self-adjoint operators gives the eigen-decomposition, and positive semidefiniteness of $K$ yields nonnegative eigenvalues. Continuity of eigenfunctions follows from $\phi_i = \lambda_i^{-1} T_K \phi_i$. Pointwise nonnegativity of the remainder kernels $K - \sum_{i \le N}\lambda_i \phi_i \otimes \phi_i$ on the diagonal gives $\sum_i \lambda_i \phi_i(x)^2 \le K(x,x)$, and Dini's theorem upgrades monotone convergence on the diagonal to uniform convergence. A good expansion adds pages for the integral operator of a kernel, the diagonal remainder inequality and the Dini step.

## Depends on

- [The kernel of an RKHS is a positive-definite kernel](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/kernel-mean-embeddings-and-maximum-mean-discrepa/reproducing-kernel/is-pos-def-kernel-kernel-value.md)
- [Spectral theorem for compact normal operators](../../../../../Analysis/operator-theory/spectral-theory/compact-normal-hilbert-basis.md)

## Proof depends on

- [Spectral theorem for compact normal operators](../../../../../Analysis/operator-theory/spectral-theory/compact-normal-hilbert-basis.md)
- [Canonical feature map of a reproducing kernel Hilbert space](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/kernel-mean-embeddings-and-maximum-mean-discrepa/reproducing-kernel/feature-map.md)
- [The kernel of an RKHS is a positive-definite kernel](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/kernel-mean-embeddings-and-maximum-mean-discrepa/reproducing-kernel/is-pos-def-kernel-kernel-value.md)

## Sources

- J. Mercer, *Functions of positive and negative type, and their connection with the theory of integral equations*, Philosophical Transactions of the Royal Society of London, Series A 209 (1909), main expansion theorem. <https://doi.org/10.1098/rsta.1909.0016>
- Ingo Steinwart, Andreas Christmann, *Support Vector Machines*, Springer (2008), Section 4.5 (Mercer's theorem). <https://doi.org/10.1007/978-0-387-77242-4>
