# Bousquet's concentration inequality for suprema of empirical processes

Bousquet's version of Talagrand's inequality concentrates the supremum $Z$ of a bounded empirical process around its expectation with variance proxy $\nu = \sigma^2 + 2 b \mathbb{E}[Z]$ and sharp explicit constants.

Let $n \ge 1$, let $X_1, \dots, X_n$ be i.i.d. random variables on a measurable space $\mathcal{X}$ with law $P$, and let $\mathcal{F}$ be a countable class of measurable functions $f : \mathcal{X} \to \mathbb{R}$ satisfying $\mathbb{E}[f(X_1)] = 0$, $\sup_{f \in \mathcal{F}} \|f\|_\infty \le b$, and wimpy variance $\sup_{f \in \mathcal{F}} \operatorname{Var}(f(X_1)) \le \sigma^2$ for constants $b > 0$ and $\sigma \ge 0$. Set

$$
Z = \sup_{f \in \mathcal{F}} \frac{1}{n} \sum_{i=1}^n f(X_i), \qquad \nu = \sigma^2 + 2 b \mathbb{E}[Z].
$$

Then for every $t > 0$ (Bousquet Theorem 2.3; Bartlett–Bousquet–Mendelson Theorem A.1),

$$
\mathbb{P}\left(Z \ge \mathbb{E}[Z] + \sqrt{\frac{2 \nu t}{n}} + \frac{b t}{3 n}\right) \le e^{-t}.
$$

Unlike McDiarmid's bounded-differences inequality, whose deviation scales as $b\sqrt{t/n}$ regardless of $\sigma$, Bousquet's inequality replaces the range $b$ in the $\sqrt{t/n}$ term by $\sqrt{\nu}$, which shrinks when $\mathcal{F}$ is localized to small-variance functions.

## Depends on

- [Bennett's inequality and its Bernstein relaxation](../../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/bennett-inequality.md)

## Proof depends on

- [Bennett's inequality and its Bernstein relaxation](../../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/bennett-inequality.md)

## Sources

- O. Bousquet, *A Bennett concentration inequality and its application to suprema of empirical processes*, Comptes Rendus Mathématique 334(6) (2002), 495–500, Theorem 2.3. <https://doi.org/10.1016/S1631-073X(02)02292-6>
- P. L. Bartlett, O. Bousquet, and S. Mendelson, *Local Rademacher complexities*, The Annals of Statistics 33(4) (2005), 1497–1537, Theorem A.1. <https://doi.org/10.1214/009053605000000282>
