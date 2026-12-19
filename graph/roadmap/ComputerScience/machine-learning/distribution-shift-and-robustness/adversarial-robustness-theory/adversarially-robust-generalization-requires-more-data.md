# Adversarially robust generalization requires more data

For a Gaussian mixture in high dimension, one sample suffices for a classifier with small standard error, but any algorithm needs about epsilon^2 sqrt(d)/log d samples to achieve small l_infinity-robust error, for perturbation radii up to a constant.

**Theorem (adversarially robust generalization requires more data).** For $\theta^\star \in \mathbb{R}^d$ and $\sigma > 0$, the $(\theta^\star, \sigma)$-Gaussian model draws $y$ uniformly from $\{\pm 1\}$ and $x \sim N(y \theta^\star, \sigma^2 I)$. The $\ell_\infty^\varepsilon$-robust classification error of $f$ is $\Pr\bigl( \exists \Delta, \|\Delta\|_\infty \le \varepsilon : f(x + \Delta) \ne y \bigr)$. There are absolute constants $c, c_1, c_2, c_3 > 0$ such that:

1. if $\|\theta^\star\|_2 = \sqrt d$ and $\sigma \le c \, d^{1/4}$, then from a single sample $(x_1, y_1)$ the linear classifier $x \mapsto \operatorname{sign}(\langle y_1 x_1, x \rangle)$ has standard classification error at most $1\%$ with high probability;
2. if $\|\theta^\star\|_2 = \sqrt d$ and $\sigma \le c_1 d^{1/4}$, then for $n$ samples and $\hat w = \frac1n \sum_i y_i x_i$, the classifier $\operatorname{sign}(\langle \hat w, x \rangle)$ has $\ell_\infty^\varepsilon$-robust classification error at most $1\%$ with high probability whenever

$$
n \ge \begin{cases} 1 & \text{for } \varepsilon \le \frac14 d^{-1/4}, \\ c_2 \, \varepsilon^2 \sqrt d & \text{for } \frac14 d^{-1/4} \le \varepsilon \le \frac14 ; \end{cases}
$$

3. if $\sigma = c_1 d^{1/4}$, $\varepsilon \ge 0$, and $\theta$ is drawn from $N(0, I_d)$ with $n$ samples drawn from the $(\theta, \sigma)$-Gaussian model, then every learning algorithm, mapping $n$ samples to a classifier, has expected $\ell_\infty^\varepsilon$-robust classification error at least $(1 - 1/d) \tfrac12$ whenever $n \le c_3 \, \varepsilon^2 \sqrt d / \log d$, the expectation being over $\theta$, the samples and the test point.

The upper bound is stated only for $\varepsilon \le \frac14$. Some restriction is necessary: for $\theta^\star = (1, \dots, 1)$ and $\varepsilon \ge 1$, the perturbation $\Delta = -y\theta^\star$ makes both classes $N(0, \sigma^2 I)$, so every classifier has robust error at least $\frac12$ whatever $n$ is.

## Expansion

The upper bounds compute the inner product $\langle \hat w, x \rangle$ and its worst case under an $\ell_\infty$ perturbation of size $\varepsilon$, which subtracts $\varepsilon \|\hat w\|_1$, and use Gaussian concentration of $\hat w$ around $\theta^\star$; the constraint $\varepsilon \le \frac14$ keeps $\varepsilon \|\hat w\|_1$ below the margin $\langle \hat w, \theta^\star \rangle \approx d$. The lower bound is Bayesian: with a Gaussian prior on $\theta$, the posterior given $n$ samples is Gaussian, and a perturbation of size $\varepsilon$ in every coordinate exceeds the posterior uncertainty unless $n \gtrsim \varepsilon^2 \sqrt d / \log d$. Pages needed: Gaussian concentration of the class-weighted mean, the robust margin of a linear classifier under $\ell_\infty$ perturbations, the Gaussian posterior computation, and the Bayesian lower-bound argument.

## Depends on

- [Adversarial robust risk and Lipschitz-margin certificates](../adversarial-robust-risk-and-lipschitz-margin-certificates.md)

## Proof depends on

- [Adversarial robust risk and Lipschitz-margin certificates](../adversarial-robust-risk-and-lipschitz-margin-certificates.md)

## Sources

- L. Schmidt, S. Santurkar, D. Tsipras, K. Talwar and A. Madry, *Adversarially robust generalization requires more data*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), 2018; numbering of arXiv:1804.11285v2, Theorems 4, 5 and 6. <https://arxiv.org/abs/1804.11285v2>
