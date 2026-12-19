# Time-zero Gaussian envelope for perturbed mixtures

**Lemma (Bennett, Carbery and Tao, Section 4, Corollary 4.2, equation (24), p. 277).** Let $d,n\geq 1$ be integers, let $M_1,\ldots,M_n$ be positive-semidefinite real symmetric $d\times d$ matrices, and let $p_1,\ldots,p_n>0$. Suppose $M_*:=\sum_{j=1}^n p_jM_j$ is positive definite. There is a $c>0$, depending only on the weights and the reference matrices, with the following property for every sufficiently small $\varepsilon>0$. For each $j\in\{1,\ldots,n\}$, let $\Omega_j$ consist of pairs $(A,v)$ with $v\in\mathbb R^d$ and $A$ a real symmetric positive-semidefinite $d\times d$ matrix satisfying $\|A^{1/2}-M_j^{1/2}\|_{\mathrm{op}}\leq\varepsilon$, using positive-semidefinite square roots and the operator norm. Let $\mu_j$ be any finite compactly supported positive Borel measure on $\Omega_j$, with total mass $\|\mu_j\|$. Define its time-zero mixture by

$$
f_j(0,x)=\int_{\Omega_j} e^{-\pi x^{\mathsf T}Ax}\,d\mu_j(A,v),\qquad x\in\mathbb R^d.
$$

Then for every $x\in\mathbb R^d$,

$$
\prod_{j=1}^n f_j(0,x)^{p_j}
\leq e^{-\pi(1-c\varepsilon)x^{\mathsf T}M_*x}\prod_{j=1}^n\|\mu_j\|^{p_j}.
$$

**Proof.** Choose $\lambda$ by the uniform matrix comparison and split $A=(M_j-\lambda\varepsilon M_*)+(A-M_j+\lambda\varepsilon M_*)$ in the exponent. The second matrix has a nonnegative quadratic form, so its exponential factor is at most $1$. The first factor is independent of $(A,v)$ and can be taken outside the integral. Raising the resulting bounds to the positive powers $p_j$ and multiplying adds the weighted matrices in the exponent:

$$
\sum_{j=1}^n p_j(M_j-\lambda\varepsilon M_*)=(1-c\varepsilon)M_*,\qquad c=\lambda\sum_{j=1}^n p_j.
$$

## Depends on

- [Perturbed Gaussian mixtures](perturbed-gaussian-mixtures.md)

## Proof depends on

- [Uniform matrix comparison for perturbed Gaussian mixtures](perturbed-gaussian-matrix-absorption.md)

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 4, Corollary 4.2 and the proof of equation (24), p. 277. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
