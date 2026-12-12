# Adversarially robust generalization requires more data

Schmidt, Santurkar, Tsipras, Talwar and Madry showed that, for a simple Gaussian model, adversarially robust classification requires polynomially more samples than standard classification.

**Theorem (Schmidt–Santurkar–Tsipras–Talwar–Madry, 2018).** For $\theta \in \mathbb{R}^d$ and $\sigma > 0$, the $(\theta, \sigma)$-Gaussian model is the distribution on $\mathbb{R}^d \times \{-1, 1\}$ in which $y$ is uniform and $x \sim N(y\theta, \sigma^2I_d)$. The $\ell_\infty^\epsilon$-robust classification error of $f$ is $\Pr[\exists x' : \|x' - x\|_\infty \le \epsilon,\ f(x') \ne y]$. There are absolute constants $c, c_1, c_2, c_3, c_4 > 0$ such that the following hold; the constants of items 2 and 3 come from two separately scoped theorems of the source (Theorems 5 and 6, which reuse the symbols $c_1, c_2$), and no relation between them is claimed:

1. (Standard learning, fixed-norm model) If $\|\theta^*\|_2 = \sqrt d$ and $\sigma \le c\,d^{1/4}$, then from a single sample $(x, y)$ the linear classifier $z \mapsto \mathrm{sign}(\langle yx, z \rangle)$ has classification error at most $1\%$ with high probability.
2. (Robust upper bound, fixed-norm model) If $\|\theta^*\|_2 = \sqrt d$ and $\sigma \le c_1d^{1/4}$, the classifier $z \mapsto \mathrm{sign}(\langle \hat w, z \rangle)$ with $\hat w = \frac1n\sum_{i=1}^ny_ix_i$ has $\ell_\infty^\epsilon$-robust error at most $1\%$ with high probability if $n \ge 1$ for $\epsilon \le \frac14d^{-1/4}$, and if $n \ge c_2\epsilon^2\sqrt d$ for $\frac14d^{-1/4} \le \epsilon \le \frac14$.
3. (Robust lower bound, Gaussian prior, Theorem 6) If $d \ge 2$, $\theta \sim N(0, I_d)$, $\sigma = c_3d^{1/4}$ and $\epsilon \ge 0$, then for every learning algorithm, the classifier it outputs from $n$ samples of the $(\theta, \sigma)$-Gaussian model has expected $\ell_\infty^\epsilon$-robust error, averaged over $\theta$ and the samples, at least $(1 - 1/d)/2$ whenever $n \le c_4\epsilon^2\sqrt d/\log d$ (for $d = 1$ the logarithm vanishes and only the trivial lower bound $0$ is claimed). The lower bound is derived from the source's Theorem 11, which bounds the expected robust error under the Gaussian prior by $\frac12\Pr_{v \sim N(0, I)}\bigl[\sqrt{n/(\sigma^2 + n)}\,\|v\|_\infty \le \epsilon\bigr]$ for every $\sigma > 0$; it is a statement about the prior average and is not transferred to the fixed-norm parameters of items 1 and 2.

The upper bounds and the lower bound are proved in different models (a fixed $\theta^*$ of norm $\sqrt d$, and a Gaussian prior on $\theta$, whose norm concentrates near $\sqrt d$); together they show that robust learning needs on the order of $\epsilon^2\sqrt d$ samples up to a logarithm, while standard learning needs one.

## Expansion

For (1), write $x = y\theta^* + \sigma g$ and a fresh point $z = y'\theta^* + \sigma g'$. Then $\langle yx, y'z \rangle = \|\theta^*\|^2 + \sigma\langle\theta^*, yg' + y'g\rangle + \sigma^2\langle g, g' \rangle$ (up to signs), with mean $d$; the cross terms have standard deviation of order $\sigma\sqrt d = O(c\,d^{3/4})$, and the noise–noise term $\sigma^2\langle g, g'\rangle$ has standard deviation $\sigma^2\sqrt d = c^2d$, which is of the same order as the mean. The error is therefore not vanishing in $d$; it is made at most $1\%$ by taking $c$ small (Chebyshev's inequality). For (2), averaging $n$ samples reduces the noise in $\hat w$, and an $\ell_\infty$ perturbation of size $\epsilon$ changes $\langle \hat w, z \rangle$ by at most $\epsilon\|\hat w\|_1$, which is small compared with the margin once $n \gtrsim \epsilon^2\sqrt d$. For (3), with the Gaussian prior the posterior of $\theta$ given the samples is Gaussian, and the source shows that the expected robust error of any classifier is at least $\frac12\Pr_{v \sim N(0, I)}\bigl[\sqrt{n/(\sigma^2 + n)}\,\|v\|_\infty \le \epsilon\bigr]$: a single perturbation in the direction of the remaining posterior uncertainty fools every classifier, not only linear ones. With $\sigma = c_3d^{1/4}$ and $n \le c_4\epsilon^2\sqrt d/\log d$, the Gaussian maximum bound $\|v\|_\infty \le \sqrt{2\log(2d^2)}$ with probability $1 - 1/d$ gives the stated bound.

Key unstated prerequisites needed before this node is ready for formalization:

- The Gaussian classification model and robust error under $\ell_\infty$ perturbations.
- Standard versus robust margins of linear classifiers.
- Bayesian lower bounds over a hypercube prior for robust classifiers.

## Depends on

- [Adversarial robust risk and Lipschitz-margin certificates](adversarial-robust-risk-and-lipschitz-margin-certificates.md)

## Proof depends on

- [Adversarial robust risk and Lipschitz-margin certificates](adversarial-robust-risk-and-lipschitz-margin-certificates.md)

## Sources

- L. Schmidt, S. Santurkar, D. Tsipras, K. Talwar and A. Madry, "Adversarially robust generalization requires more data", Advances in Neural Information Processing Systems 31 (2018), [proceedings.neurips.cc](https://proceedings.neurips.cc/paper_files/paper/2018/hash/f708f064faaf32a43e4d3c784e6af9ea-Abstract.html) (Theorem 4 for standard learning from one sample; Theorem 5 for the robust upper bound in the fixed-norm model; Theorems 6 and 11 for the lower bound under the Gaussian prior).
