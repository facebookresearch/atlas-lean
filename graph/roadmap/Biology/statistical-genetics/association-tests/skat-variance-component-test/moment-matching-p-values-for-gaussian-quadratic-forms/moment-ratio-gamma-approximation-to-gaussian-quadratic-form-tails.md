# Moment-ratio gamma approximation to Gaussian quadratic form tails

**Setting.** Let $X\sim\mathcal{N}(\mu,\Sigma)$ in $\mathbb{R}^n$ with $\Sigma$ positive definite, let $A \ne 0$ be positive semidefinite, and $Q = X^\top A X$. Then $Q$ has finite moments of every order and its moment-generating function is finite near zero, and $\Sigma^{1/2}$ is invertible. Writing $M = (\Sigma^{1/2})^\top A\Sigma^{1/2} = P\Lambda P^\top$ with $P$ orthogonal and $\Lambda = \operatorname{diag}(\lambda) \ne 0$, $\lambda \ge 0$, one has $Q \overset{d}{=} (Z+\tilde\mu)^\top\Lambda(Z+\tilde\mu)$ with $Z$ standard normal and $\tilde\mu = P^\top(\Sigma^{1/2})^{-1}\mu$; for $\mu = 0$ this is the weighted chi-square sum $\sum_j \lambda_j Z_j^2$. Its cumulants $c_k$, $k \ge 1$, the derivatives at zero of its cumulant-generating function, are

$$c_k = 2^{k-1}(k-1)!\bigl(\operatorname{tr}(\Lambda^k) + k\,\tilde\mu^\top\Lambda^k\tilde\mu\bigr) = 2^{k-1}(k-1)!\bigl(\operatorname{tr}((A\Sigma)^k) + k\,\mu^\top(A\Sigma)^{k-1}A\mu\bigr),$$

with mean $\mu_Q = c_1$, variance $\sigma_Q^2 = c_2$, skewness $\gamma_Q = c_3/c_2^{3/2}$ and kurtosis $\kappa_Q = c_4/c_2^2 + 3$. Moreover $c_2, c_3, c_4 > 0$, $\gamma_Q > 0$ and $\kappa_Q > 3$.

**Gamma reference law.** For every $\alpha > 0$, $Y\sim\mathrm{Gamma}(\alpha,1)$ is a probability law with finite moments of every order, mean $\alpha$, variance $\alpha$, skewness $2/\sqrt\alpha$ and kurtosis $3 + 6/\alpha$.

**Moment-ratio (MR) fit.** The shape

$$\alpha^* = \frac{9\,\gamma_Q^2}{(\kappa_Q-3)^2} > 0$$

is the unique $\alpha > 0$ for which the ratio of the skewness of $\mathrm{Gamma}(\alpha,1)$ to its excess kurtosis equals $\gamma_Q/(\kappa_Q - 3)$. With $a^* = \sigma_Q/\sqrt{\alpha^*} > 0$ and $b^* = \mu_Q - a^*\alpha^*$, the positive affine fit $T = a^*Y + b^*$, $Y\sim\mathrm{Gamma}(\alpha^*,1)$, matches the mean and variance of $Q$. Its skewness and kurtosis are those of $Y$, not necessarily those of $Q$: the fit matches the **ratio** of skewness to excess kurtosis, not the two quantities separately. For every $q$

$$P(T > q) = 1 - F_Y\Bigl(\tfrac{\sqrt{\alpha^*}}{\sigma_Q}(q-\mu_Q) + \alpha^*\Bigr),$$

where $F_Y$ is the CDF of $\mathrm{Gamma}(\alpha^*,1)$. This is the MR approximation to $P(Q > q)$.

**Minimized-error (ME) variant.** Let $e(\alpha) = (2/\sqrt\alpha-\gamma_Q)^2 + (3 + 6/\alpha-\kappa_Q)^2$. The equation $\gamma_Q\alpha^{3/2} - 2(10-3\kappa_Q)\alpha - 36 = 0$ has exactly one positive root, and a positive $\alpha$ minimizes $e$ over all positive arguments if and only if it is that root.

## Expansion

In a principal direction the log moment-generating function contributes
$-\tfrac12\log(1-2t\lambda_j)+t\lambda_j\tilde\mu_j^2/(1-2t\lambda_j)$.
Summing and differentiating near zero gives the exact cumulants. The approximation enters
only when the affine gamma law replaces the quadratic form in a tail calculation.

For the minimized-error criterion put $u=1/\sqrt{\alpha}$. The error becomes a quartic
$E(u)=(2u-\gamma_Q)^2+(3+6u^2-\kappa_Q)^2$. If $w>0$ is a stationary point, then

$$E(u)-E(w)=(u-w)^2\bigl(36(u+w)^2+2\gamma_Q/w\bigr).$$

The second factor is positive, so any such point is the unique global minimizer.

Statement prerequisites:

- [Standard Gaussian quadratic form as a weighted chi-square sum](../std-gaussian-map-inner-eq-weighted-chi-s.md)

## Sources

- Hong Zhang, Judong Shen and Zheyang Wu, "A Fast and Accurate Approximation to the Distributions of Quadratic Forms of Gaussian Variables", *Journal of Computational and Graphical Statistics* 31 (2022), 304–311, <https://doi.org/10.1080/10618600.2021.2000423>. Numbering as in the preprint arXiv:2005.00905v2, <https://arxiv.org/abs/2005.00905v2>: Section 2 (Lemma 2.1, moment-ratio and minimized-error methods).
