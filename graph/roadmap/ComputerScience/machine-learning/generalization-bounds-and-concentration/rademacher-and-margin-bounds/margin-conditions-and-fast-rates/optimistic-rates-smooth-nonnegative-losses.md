# Optimistic rates for smooth nonnegative losses

For smooth nonnegative losses, empirical risk minimization enjoys optimistic rates that interpolate between $1/n$ when the best risk is zero and $1/\sqrt{n}$ in general, scaled by the class's Rademacher complexity.

Let $\phi : \mathbb{R} \times \mathcal{Y} \to [0, \infty)$ be nonnegative and $H$-smooth in its first argument ($|\phi'(t, y) - \phi'(s, y)| \le H|t - s|$), with values in $[0, b]$ on the relevant range, and let $\mathcal{F}$ be a class of real predictors with worst-case Rademacher complexity $\mathfrak{R}_n(\mathcal{F})$. Let $L(f) = \mathbb{E}\phi(f(X), Y)$, $\hat L(f)$ its empirical version on $n \ge 3$ i.i.d. samples, and $L^\star = \inf_{f \in \mathcal{F}} L(f)$.

**Theorem (Srebro-Sridharan-Tewari).** There is an absolute constant $K$ such that for every $\delta \in (0, 1/2)$, with probability at least $1 - \delta$, simultaneously for all $f \in \mathcal{F}$,

$$
L(f) \le \hat L(f) + K\Big( \sqrt{\hat L(f)}\Big( \sqrt{H}\log^{1.5}n\,\mathfrak{R}_n(\mathcal{F}) + \sqrt{\frac{b\log(1/\delta)}{n}} \Big) + H\log^{3}n\,\mathfrak{R}_n^{2}(\mathcal{F}) + \frac{b\log(1/\delta)}{n} \Big).
$$

Consequently the empirical risk minimizer $\hat f$ satisfies $L(\hat f) - L^\star \le K'\big(\sqrt{L^\star}(\sqrt H\log^{1.5}n\,\mathfrak{R}_n + \sqrt{b\log(1/\delta)/n}) + H\log^3 n\,\mathfrak{R}_n^2 + b\log(1/\delta)/n\big)$; for linear predictors with $\mathfrak{R}_n \le B/\sqrt n$ this is $O\big(\frac{HB^2\log^3 n + b\log(1/\delta)}{n} + \sqrt{L^\star\,\frac{HB^2\log^3 n + b\log(1/\delta)}{n}}\big)$.

## Expansion

The key lemma is a self-bounding property of smooth nonnegative functions, $|\phi'(t)| \le \sqrt{4H\phi(t)}$, which makes the loss class restricted to $\{f : \hat L(f) \le r\}$ Lipschitz with constant $\sqrt{Hr}$ in a localized sense. A Dudley-type bound on the local Rademacher complexity of the loss class via fat-shattering and the $L_\infty$ covering of $\mathcal{F}$ then feeds the localized analysis of Bartlett, Bousquet and Mendelson, whose fixed point gives the optimistic rate. A good expansion adds pages for the self-bounding lemma and the local complexity bound for smooth losses.

## Depends on

- [Empirical Rademacher complexity](../../rademacher-complexity/rademacher-complexity.md)
- [Bartlett–Bousquet–Mendelson localized Rademacher fixed-point bound](../localized-rademacher-and-fast-rates/bbm-localized-rademacher-fixed-point-bound.md)

## Proof depends on

- [Bartlett–Bousquet–Mendelson localized Rademacher fixed-point bound](../localized-rademacher-and-fast-rates/bbm-localized-rademacher-fixed-point-bound.md)
- [Unique positive fixed point of a sub-root function](../localized-rademacher-and-fast-rates/sub-root-unique-positive-fixed-point.md)
- [Dudley's entropy integral bound for empirical Rademacher complexity](../dudley-entropy-integral-for-rademacher-complexity.md)
- [Stability and oracle inequality of RLM for smooth nonnegative losses](../../../supervised-learning/regularized-loss-minimization-and-sgd/smooth-loss-rlm-stability-and-oracle-inequality.md)

## Sources

- Nathan Srebro, Karthik Sridharan, Ambuj Tewari, *Smoothness, low noise and fast rates*, Advances in Neural Information Processing Systems 23 (NIPS 2010), Theorem 1 and Section 2. [https://proceedings.neurips.cc/paper_files/paper/2010/hash/76cf99d3614e23eabab16fb27e944bf9-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2010/hash/76cf99d3614e23eabab16fb27e944bf9-Abstract.html)
