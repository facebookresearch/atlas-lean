# Neyman–Pearson halfspace optimality and tightness of the randomized-smoothing L2 radius

For shifted isotropic Gaussians $\mathcal{N}(x, \sigma^2 I)$ and $\mathcal{N}(x + \delta, \sigma^2 I)$, the monotone likelihood ratio makes a halfspace perpendicular to $\delta$ the exact Neyman–Pearson extremizer, proving tightness of $R = \sigma \Phi^{-1}(p_A)$.

Let $d \ge 1$, $\sigma > 0$, $x \in \mathbb{R}^d$, and $\delta \in \mathbb{R}^d \setminus \{0\}$. Let $X \sim \mathcal{N}(x, \sigma^2 I_d)$ and $Y \sim \mathcal{N}(x + \delta, \sigma^2 I_d)$ with densities $p_X, p_Y$ on $\mathbb{R}^d$, and let $\Phi$ and $\Phi^{-1}$ be the standard normal CDF and quantile function.

1. **Monotone likelihood ratio and halfspace extremizer (Cohen, Rosenfeld, and Kolter, Lemmas 3–4).** For every $z \in \mathbb{R}^d$, the likelihood ratio

$$
\Lambda(z) = \frac{p_Y(z)}{p_X(z)} = \exp\!\left(\frac{\langle \delta, z - x \rangle - \frac{1}{2}\|\delta\|_2^2}{\sigma^2}\right)
$$

is a strictly increasing function of the scalar projection $T(z) = \langle \delta / \|\delta\|_2,\, (z - x) / \sigma \rangle$. Consequently, for any $p_A \in (0, 1)$, the halfspace $H = \{z \in \mathbb{R}^d : T(z) \le \Phi^{-1}(p_A)\}$ satisfies $\Pr(X \in H) = p_A$, $\Pr(Y \in H) = \Phi(\Phi^{-1}(p_A) - \|\delta\|_2 / \sigma)$, and attains the Neyman–Pearson minimum among all measurable $h : \mathbb{R}^d \to [0, 1]$ with $\mathbb{E}[h(X)] \ge p_A$:

$$
\mathbb{E}[h(Y)] \ge \Pr(Y \in H) = \Phi\!\left(\Phi^{-1}(p_A) - \frac{\|\delta\|_2}{\sigma}\right).
$$

Applying this to $h = \mathbf{1}_{f = a}$ for a measurable classifier $f : \mathbb{R}^d \to Y$ with $\Pr(f(X) = a) \ge p_A > 1/2$ yields the deterministic certified radius $R = \sigma \Phi^{-1}(p_A)$ (Theorem 1, linked below).


2. **Exact tightness of the certified radius (Theorem 2).** For any $p_A \in (1/2, 1)$ and any perturbation $\delta \in \mathbb{R}^d$ with $\|\delta\|_2 > \sigma \Phi^{-1}(p_A)$, the binary linear halfspace base classifier $f_H(z) = a$ for $z \in H$ and $f_H(z) = b \ne a$ for $z \notin H$ achieves $\Pr(f_H(X) = a) = p_A$ at $x$ yet satisfies $\Pr(f_H(Y) = a) = \Phi(\Phi^{-1}(p_A) - \|\delta\|_2 / \sigma) < 1/2$, flipping the smoothed prediction to $b$ at $x + \delta$. Hence no certified $\ell_2$ radius strictly larger than $\sigma \Phi^{-1}(p_A)$ can hold uniformly over base classifiers with top probability $p_A$ (and, when $p_A + p_B \le 1$, analogously for the radius $\frac{\sigma}{2}(\Phi^{-1}(p_A) - \Phi^{-1}(p_B))$ with runner-up bound $p_B$; Theorem 2).

**Proof of (1).** Set $c_0 = \exp\bigl(\frac{\|\delta\|_2}{\sigma} \Phi^{-1}(p_A) - \frac{\|\delta\|_2^2}{2\sigma^2}\bigr) > 0$, so $H = \{z : \Lambda(z) \le c_0\}$. On $H^c$, $h - \mathbf{1}_H = h \ge 0$ and $\Lambda > c_0$; on $H$, $h - \mathbf{1}_H = h - 1 \le 0$ and $\Lambda \le c_0$. Thus $(h(z) - \mathbf{1}_H(z))(\Lambda(z) - c_0) \ge 0$ everywhere. Integrating against $p_X(z)\,dz$ gives $\mathbb{E}[h(Y)] - \Pr(Y \in H) \ge c_0 (\mathbb{E}[h(X)] - \Pr(X \in H)) \ge 0$, and $T(X) \sim \mathcal{N}(0, 1)$, $T(Y) \sim \mathcal{N}(\|\delta\|_2 / \sigma, 1)$ give the exact probabilities.

## Depends on

- [Certified radius for randomized smoothing](../randomized-smoothing-the-certified-radius/smoothed-prob-lt-of-norm-lt-quantile.md)
- [Gaussian Neyman–Pearson shift bound](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/translates-and-affine-images-of-the-standard-gau/std-gaussian-shift-lower.md)
- [Neyman–Pearson lemma](../../../../Probability/hypothesis-testing/neyman-pearson-dominated-two-simple.md)

## Proof depends on

- [Certified radius for randomized smoothing](../randomized-smoothing-the-certified-radius/smoothed-prob-lt-of-norm-lt-quantile.md)
- [Gaussian Neyman–Pearson shift bound](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/translates-and-affine-images-of-the-standard-gau/std-gaussian-shift-lower.md)
- [Neyman–Pearson lemma](../../../../Probability/hypothesis-testing/neyman-pearson-dominated-two-simple.md)

## Sources

- J. M. Cohen, E. Rosenfeld, and J. Z. Kolter, *Certified adversarial robustness via randomized smoothing*, Proceedings of the 36th International Conference on Machine Learning (ICML 2019), PMLR 97, 1310–1320, Lemmas 3–4 and Theorems 1–2 (tightness proof in Appendix A). <https://proceedings.mlr.press/v97/cohen19c.html>
