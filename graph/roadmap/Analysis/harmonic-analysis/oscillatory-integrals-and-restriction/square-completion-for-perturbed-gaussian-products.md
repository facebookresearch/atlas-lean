# Completion of the square for perturbed Gaussian products

**Lemma (Bennett–Carbery–Tao, Section 4, proof of Proposition 4.1).** Fix an array $(A_{j,k},v_{j,k})$ as in the [integer-power product integral for perturbed Gaussian mixtures](integer-power-perturbed-gaussian-product-integral.md). Thus the real symmetric positive semidefinite matrices $A_{j,k}$ and the velocities $v_{j,k}\in\mathbb R^d$ are indexed by $1\leq j\leq n$ and $1\leq k\leq p_j$, where each $p_j$ is a positive integer. Suppose the sum $A_*=\sum_{j=1}^n\sum_{k=1}^{p_j}A_{j,k}$ is positive definite. Define the weighted average velocity $\bar v$ and the weighted variance $\delta$ by

$$
\bar v=A_*^{-1}\sum_{j=1}^n\sum_{k=1}^{p_j}A_{j,k}v_{j,k},
\qquad
\delta=\sum_{j=1}^n\sum_{k=1}^{p_j}\langle A_{j,k}v_{j,k},v_{j,k}\rangle-\langle A_*\bar v,\bar v\rangle,
$$

where $\langle\cdot,\cdot\rangle$ is the Euclidean inner product. For every $t\geq 0$ and $x\in\mathbb R^d$,

$$
\sum_{j=1}^n\sum_{k=1}^{p_j}\langle A_{j,k}(x-tv_{j,k}),x-tv_{j,k}\rangle
=\langle A_*(x-t\bar v),x-t\bar v\rangle+\delta t^2.
$$

## Depends on

- [Integer-power product integral for perturbed Gaussian mixtures](integer-power-perturbed-gaussian-product-integral.md)

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 4, proof of Proposition 4.1, p. 280, the square completion and average velocity immediately preceding equation (30), and the variance in equation (30). [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
