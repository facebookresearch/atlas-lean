# Adamczak tail inequality for suprema of unbounded empirical processes

When the envelope of a centered class has a finite $\psi_\alpha$ Orlicz norm, the supremum of the empirical process deviates from $(1 \pm \eta)$ times its mean with a Gaussian tail governed by the weak variance plus a Weibull-type tail governed by the envelope.

Let $X_1, \dots, X_n$ be independent random variables in a measurable space, $F$ a nonempty countable class of measurable functions with $\mathbb{E}f(X_i) = 0$ for all $f \in F$ and $i$, and $\alpha \in (0, 1]$. Assume $\big\|\max_{i \le n}\sup_{f \in F}|f(X_i)|\big\|_{\psi_\alpha} < \infty$, where $\|\xi\|_{\psi_\alpha} = \inf\{c > 0 : \mathbb{E}\exp(|\xi|^\alpha/c^\alpha) \le 2\}$. Let

$$
Z = \sup_{f \in F}\Big|\sum_{i=1}^{n}f(X_i)\Big|, \qquad \sigma^{2} = \sup_{f \in F}\sum_{i=1}^{n}\mathbb{E}f(X_i)^{2}, \qquad M = \Big\|\max_{i \le n}\sup_{f \in F}|f(X_i)|\Big\|_{\psi_\alpha} .
$$

**Theorem (Adamczak).** For every $\eta \in (0,1)$ and $\delta > 0$ there is a constant $C = C(\alpha, \eta, \delta)$ such that for all $t > 0$, with $t/0$ read as $+\infty$,

$$
\Pr\big( Z \ge (1 + \eta)\mathbb{E}Z + t \big) \le \exp\Big( -\frac{t^{2}}{2(1+\delta)\sigma^{2}} \Big) + 3\exp\Big( -\Big(\frac{t}{CM}\Big)^{\alpha} \Big),
$$

$$
\Pr\big( Z \le (1 - \eta)\mathbb{E}Z - t \big) \le \exp\Big( -\frac{t^{2}}{2(1+\delta)\sigma^{2}} \Big) + 3\exp\Big( -\Big(\frac{t}{CM}\Big)^{\alpha} \Big),
$$

with the conventions $\exp(-t^2/0) = 0$ and $\exp(-(t/0)^\alpha) = 0$ for $t > 0$. In the degenerate case $M = 0$ all $f(X_i)$ vanish almost surely, $Z = \mathbb{E}Z = 0$, and both events are impossible for $t > 0$, consistent with the conventions.

## Expansion

Truncate each summand at a level $\rho$ proportional to $\mathbb{E}\max_i\sup_f|f(X_i)|$: the bounded part satisfies Talagrand's inequality (with constants of Bousquet or Klein-Rio type), giving the Gaussian term with the slack $(1 \pm \eta)$ in the mean, while the unbounded remainder is controlled by the Hoffmann-Jorgensen inequality and Talagrand's moment estimates for sums of independent processes, which yield the $\psi_\alpha$ tail through the envelope norm $M$. A good expansion adds pages for Orlicz norms, the truncation step and the Hoffmann-Jorgensen inequality.

## Depends on

- [Bousquet's concentration inequality for suprema of empirical processes](../localized-rademacher-and-fast-rates/bousquet-talagrand-empirical-process-inequality.md)
- [Klein-Rio concentration around the mean for suprema of empirical processes](klein-rio-empirical-process-lower-tail.md)

## Proof depends on

- [Bousquet's concentration inequality for suprema of empirical processes](../localized-rademacher-and-fast-rates/bousquet-talagrand-empirical-process-inequality.md)
- [Klein-Rio concentration around the mean for suprema of empirical processes](klein-rio-empirical-process-lower-tail.md)
- [Concentration of the uniform deviation](../../bounded-differences-uniform-deviation.md)

## Sources

- Radoslaw Adamczak, *A tail inequality for suprema of unbounded empirical processes with applications to Markov chains*, Electronic Journal of Probability 13 (2008), Theorem 4 (tail inequality for unbounded classes). <https://doi.org/10.1214/EJP.v13-521>
