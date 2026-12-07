# Fisher–Hartwig Toeplitz determinant asymptotics for CUE characteristic polynomials

By Heine's identity and the Deift–Its–Krasovsky Fisher–Hartwig theorem, exponential moments $\mathbb{E}\bigl[\prod_{r=1}^m |\det(I - e^{-i\theta_r} U_N)|^{2\alpha_r}\bigr]$ of CUE characteristic polynomials admit exact power-law asymptotics in $N$ with explicit Barnes $G$-function prefactors.

Let $U_N$ be Haar-distributed on $U(N)$ ($N \ge 1$). Fix an integer $m \ge 1$, distinct angles $\theta_1, \dots, \theta_m \in [0, 2\pi)$, and complex parameters $\alpha_1, \dots, \alpha_m \in \mathbb{C}$ satisfying $\operatorname{Re} \alpha_r > -\frac{1}{2}$ for every $1 \le r \le m$. Define the symbol on the unit circle $f(z) := \prod_{r=1}^m |z - e^{i\theta_r}|^{2\alpha_r}$ ($|z| = 1$), and let $D_N(f) := \det\bigl(\widehat{f}_{j - k}\bigr)_{0 \le j, k \le N - 1}$ be its $N \times N$ Toeplitz determinant, where $\widehat{f}_n = \frac{1}{2\pi}\int_0^{2\pi} f(e^{i\theta}) e^{-in\theta}\, d\theta$.

1. **Heine–Szegő identity:** For all $N \ge 1$,

    $$
    \mathbb{E}_{U_N \sim \mathrm{CUE}_N}\!\left[\prod_{r=1}^m \bigl|\det(I - e^{-i\theta_r} U_N)\bigr|^{2\alpha_r}\right] = D_N(f).
    $$

2. **Fisher–Hartwig asymptotic formula:** As $N \to \infty$,

    $$
    D_N(f) = (1 + o(1)) \prod_{1 \le r < s \le m} \bigl|e^{i\theta_r} - e^{i\theta_s}\bigr|^{-2\alpha_r \alpha_s} \prod_{r=1}^m \frac{G(1 + \alpha_r)^2}{G(1 + 2\alpha_r)}\, N^{\alpha_r^2},
    $$

    where $G$ is the Barnes $G$-function satisfying $G(z + 1) = \Gamma(z) G(z)$ and $G(1) = 1$. In particular, for a single point $m = 1$ with real $\alpha > -1/2$, $\mathbb{E}[|\det(I - e^{-i\theta} U_N)|^{2\alpha}] \sim \frac{G(1 + \alpha)^2}{G(1 + 2\alpha)} N^{\alpha^2}$, confirming the variance growth $\operatorname{Var}(\log|\det(I - e^{-i\theta} U_N)|) = \frac{1}{2}\log N + O(1)$ and pairwise logarithmic covariance $-\frac{1}{2}\log|e^{i\theta_r} - e^{i\theta_s}|$.

## Depends on

- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)

## Proof depends on

- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)
- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md)

## Sources

- P. Deift, A. Its, and I. Krasovsky, *Asymptotics of Toeplitz, Hankel, and Toeplitz+Hankel determinants with Fisher–Hartwig singularities*, Ann. of Math. (2) 174 (2011), no. 2, 1243–1299, [DOI](https://doi.org/10.4007/annals.2011.174.2.12), Section 1, Theorem 1.1 and Corollary 1.2.
- J. P. Keating and N. C. Snaith, *Random matrix theory and $\zeta(1/2 + it)$*, Comm. Math. Phys. 214 (2000), no. 1, 57–89, [DOI](https://doi.org/10.1007/s002200000261), Section 2, equation (14) (for $m = 1$ via Selberg's integral).
