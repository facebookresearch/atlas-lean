# Optimistic rates for smooth nonnegative losses

For smooth nonnegative losses, empirical risk minimization enjoys optimistic rates that interpolate, up to logarithms, between the squared Rademacher complexity of the class when the best risk is zero and the complexity itself in general; for linear classes with $\mathfrak{R}_n \le B/\sqrt n$, $B$ fixed, these are of order $1/n$ and $1/\sqrt{n}$.

Let $\phi : \mathbb{R} \times \mathcal{Y} \to [0, \infty)$ be nonnegative and $H$-smooth in its first argument ($|\phi'(t, y) - \phi'(s, y)| \le H|t - s|$), with values in $[0, b]$ on the relevant range, and let $\mathcal{F}$ be a nonempty countable class of measurable real predictors with measurable losses $(x, y) \mapsto \phi(f(x), y)$ and with worst-case Rademacher complexity $\mathfrak{R}_n(\mathcal{F})$. Let $L(f) = \mathbb{E}\phi(f(X), Y)$, $\hat L(f)$ its empirical version on $n \ge 3$ i.i.d. samples, and $L^\star = \inf_{f \in \mathcal{F}} L(f)$.

**Theorem (Srebro-Sridharan-Tewari).** There is an absolute constant $K$ such that for every $\delta \in (0, 1/2)$, with probability at least $1 - \delta$, simultaneously for all $f \in \mathcal{F}$,

$$
L(f) \le \hat L(f) + K\Big( \sqrt{\hat L(f)}\Big( \sqrt{H}\log^{1.5}n\,\mathfrak{R}_n(\mathcal{F}) + \sqrt{\frac{b\log(1/\delta)}{n}} \Big) + H\log^{3}n\,\mathfrak{R}_n^{2}(\mathcal{F}) + \frac{b\log(1/\delta)}{n} \Big).
$$

Consequently an empirical risk minimizer $\hat f$, when one exists and is chosen measurably, satisfies $L(\hat f) - L^\star \le K'\big(\sqrt{L^\star}(\sqrt H\log^{1.5}n\,\mathfrak{R}_n + \sqrt{b\log(1/\delta)/n}) + H\log^3 n\,\mathfrak{R}_n^2 + b\log(1/\delta)/n\big)$; for linear predictors with $\mathfrak{R}_n \le B/\sqrt n$ this is $O\big(\frac{HB^2\log^3 n + b\log(1/\delta)}{n} + \sqrt{L^\star\,\frac{HB^2\log^3 n + b\log(1/\delta)}{n}}\big)$.

## Expansion

The key lemma is a self-bounding property of smooth nonnegative functions, $|\phi'(t)| \le \sqrt{4H\phi(t)}$, which, applied at both endpoints, bounds the empirical $L_2$ distance between the loss vectors of two predictors with $\hat L \le r$ by a universal constant times $\sqrt{Hr}$ times the largest distance between their predictions on the sample. A Dudley-type bound on the local Rademacher complexity of the loss class via fat-shattering and the $L_\infty$ covering of $\mathcal{F}$ then feeds the localized analysis of Bartlett, Bousquet and Mendelson, whose fixed point gives the optimistic rate. A good expansion adds pages for the self-bounding lemma and the local complexity bound for smooth losses.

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
