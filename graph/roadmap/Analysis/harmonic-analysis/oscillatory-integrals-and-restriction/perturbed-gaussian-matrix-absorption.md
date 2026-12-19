# Uniform matrix comparison for perturbed Gaussian mixtures

**Lemma (Bennett, Carbery and Tao, Section 4, proof of Corollary 4.2, p. 277, and (26), p. 278).** Let $d,n\geq 1$ be integers, let $M_1,\ldots,M_n$ be positive-semidefinite real symmetric $d\times d$ matrices, and let $p_1,\ldots,p_n>0$. Suppose $M_*:=\sum_{j=1}^n p_jM_j$ is positive definite. There is a $\lambda>0$, depending only on the weights and the reference matrices, such that for every sufficiently small $\varepsilon>0$, every $j\in\{1,\ldots,n\}$, and every real symmetric positive-semidefinite $d\times d$ matrix $A$ satisfying $\|A^{1/2}-M_j^{1/2}\|_{\mathrm{op}}\leq\varepsilon$, the matrix $A-M_j+\lambda\varepsilon M_*$ is positive definite. The square roots are the positive-semidefinite ones, and $\|\cdot\|_{\mathrm{op}}$ is the operator norm induced by the Euclidean norm.

**Proof.** Write $D=A^{1/2}-M_j^{1/2}$ and expand the square without assuming that the matrices commute:

$$
A-M_j=DM_j^{1/2}+M_j^{1/2}D+D^2.
$$

Since $\|D\|_{\mathrm{op}}\leq\varepsilon$, the triangle inequality and submultiplicativity give, for $0<\varepsilon\leq1$,

$$
\|A-M_j\|_{\mathrm{op}}\leq(2\|M_j^{1/2}\|_{\mathrm{op}}+\varepsilon)\varepsilon\leq K\varepsilon,
\qquad K:=2\max_{1\leq k\leq n}\|M_k^{1/2}\|_{\mathrm{op}}+1.
$$

The symmetric matrix $A-M_j$ thus has quadratic form bounded below by $-K\varepsilon\|x\|^2$ for every $x\in\mathbb R^d$, where $\|x\|$ is the Euclidean norm. The positive definiteness of $M_*$ gives $x^{\mathsf T}M_*x\geq c_0\|x\|^2$ for some $c_0>0$. Consequently the quadratic form of $A-M_j+\lambda\varepsilon M_*$ is at least $(\lambda c_0-K)\varepsilon\|x\|^2$. Choosing $\lambda>K/c_0$ makes it positive for every nonzero $x$, uniformly in $j$ and $A$.

## Depends on

- [Perturbed Gaussian mixtures](perturbed-gaussian-mixtures.md)

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 4, proof of Corollary 4.2, p. 277, and equations (25)–(26), p. 278. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
