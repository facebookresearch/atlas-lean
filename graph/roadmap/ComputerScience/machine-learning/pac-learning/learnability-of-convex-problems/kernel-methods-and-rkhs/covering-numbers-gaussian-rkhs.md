# Covering numbers of unit balls of Gaussian RKHSs

Balls of the Gaussian-kernel RKHS on a compact subset of $\mathbb{R}^d$ have uniform-norm metric entropy only polylogarithmic in the inverse radius, at most of order $(\log(1/\eta))^{d+1}$.

Let $X \subseteq \mathbb{R}^d$ be compact, $\sigma > 0$, $K_\sigma(x, y) = \exp(-\|x - y\|^2/\sigma^2)$ the Gaussian kernel with RKHS $\mathcal{H}_\sigma$, and for $R > 0$ let $B_R = \{f \in \mathcal{H}_\sigma : \|f\|_{\mathcal{H}_\sigma} \le R\}$, regarded as a subset of $C(X)$ with the uniform norm. Let $N(B_R, \eta)$ be the minimal number of uniform-norm balls of radius $\eta$ covering $B_R$.

**Theorem (Zhou).** There is a constant $C$ depending only on $d$, $\sigma$ and $X$ such that for every $0 < \eta < R/2$,

$$
\log N(B_R, \eta) \le C\Big(\log\frac{R}{\eta}\Big)^{d + 1} .
$$

This is an upper bound; it can be far from tight for degenerate domains (for a single point the entropy is only of order $\log(R/\eta)$). It is much smaller than the uniform-norm entropy of order $\eta^{-d/s}$ of balls of the Sobolev space $H^s$, $s > d/2$, on a bounded domain with regular (for example Lipschitz) boundary, which is what makes Gaussian kernel classes small for learning-theoretic purposes.

## Expansion

Elements of $\mathcal{H}_\sigma$ extend to entire functions whose Taylor coefficients decay factorially, with bounds controlled by the RKHS norm. Approximating $f \in B_R$ by its Taylor polynomial of degree $N \asymp \log(R/\eta)$ on $X$ reduces covering $B_R$ to covering a ball in the finite-dimensional space of polynomials of degree $N$ in $d$ variables, of dimension $\binom{N + d}{d} \asymp N^d$, whose entropy at scale $\eta$ is at most of order $N^d \log(R/\eta)$. A good expansion adds pages for the Taylor-coefficient bound in the Gaussian RKHS and the finite-dimensional covering step.

## Depends on

- [Canonical feature map of a reproducing kernel Hilbert space](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/kernel-mean-embeddings-and-maximum-mean-discrepa/reproducing-kernel/feature-map.md)
- [Empirical Covering Number](../../../generalization-bounds-and-concentration/rademacher-complexity/empirical-covering-number.md)

## Proof depends on

- [Canonical feature map of a reproducing kernel Hilbert space](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/kernel-mean-embeddings-and-maximum-mean-discrepa/reproducing-kernel/feature-map.md)

## Sources

- Ding-Xuan Zhou, *The covering number in learning theory*, Journal of Complexity 18(3) (2002), Theorem 5 and Section 3 (covering numbers of Gaussian kernel balls). <https://doi.org/10.1006/jcom.2002.0635>
