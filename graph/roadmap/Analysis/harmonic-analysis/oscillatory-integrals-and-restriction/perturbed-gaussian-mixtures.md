# Perturbed Gaussian mixtures

Let $d,n\geq1$ be integers, let $\varepsilon>0$, and let $M_1,\ldots,M_n$ be positive-semidefinite real symmetric $d\times d$ matrices. A symmetric matrix $A\geq_{\mathrm{pd}}0$ is positive semidefinite; $A^{1/2}$ denotes its positive-semidefinite square root. The norm $\|A\|$ is the [operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md) for the Euclidean norm.

For $1\leq j\leq n$, let $\Omega_j$ be a collection of pairs $(A,v)$ satisfying

$$
v\in\mathbb R^d,\qquad A\geq_{\mathrm{pd}}0,\qquad
\|A^{1/2}-M_j^{1/2}\|\leq\varepsilon.
$$

Let $\mu_j$ be a finite compactly supported positive Borel measure on $\Omega_j$. Define, for $t\geq0$ and $x\in\mathbb R^d$,

$$
f_j(t,x)=\int_{\Omega_j}
\exp\bigl(-\pi\langle A(x-vt),x-vt\rangle\bigr)\,d\mu_j(A,v),
$$

where $\langle\cdot,\cdot\rangle$ is the Euclidean inner product. The definition permits zero matrices, zero measures, and empty $\Omega_j$ with their zero measures. Write $\|\mu_j\|=\mu_j(\Omega_j)$ for total mass.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Expansion

The [operator-norm estimate](operator-norm-control-for-perturbed-gaussian-matrices.md) converts square-root closeness into a bound on the matrices themselves. The [integer-power product integral](integer-power-perturbed-gaussian-product-integral.md) expresses the powered mixtures using repeated matrix–velocity samples; for nonzero masses the [Gaussian weighting](gaussian-weighted-probability-measure.md) gives probability laws; when the sampled matrix sum is positive definite, [square completion](square-completion-for-perturbed-gaussian-products.md) isolates the velocity variance. The remaining steps toward [Approximate monotonicity of perturbed Gaussian mixtures](perturbed-gaussian-approximate-monotonicity.md) are the determinant-weighted moment expansion and the extrapolation from positive integer to positive real powers. The ensuing estimate at time one is stated in [Determinant bound for perturbed Gaussian mixtures](perturbed-gaussian-determinant-bound.md).

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 4, operator-norm convention and definition of $f_j$ in the proposition on approximate monotonicity. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
