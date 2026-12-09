# Recursive stopping-boundary calibration for Type I error control

For canonical joint-normal sequential test statistics and any strictly increasing alpha-spending function, recursively choosing each interim critical value to match the incremental exit probability controls overall Type I error at exactly $\alpha^*(t_K)$ without requiring pre-specified look times.

**Theorem (Lan–DeMets recursive boundary calibration).** Let $(Z_1, \dots, Z_K)$ follow the [canonical joint-normal distribution](canonical-joint-normal-information-time-statistics.md) under the null hypothesis $\theta = 0$ at information fractions $0 = t_0 < t_1 < \dots < t_K \le 1$, and let $\alpha^* : [0, 1] \to [0, \alpha]$ be a strictly increasing [alpha-spending function](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/group-sequential-designs-and-alpha-spending/is-alpha-spending-function.md) with $\alpha < 1$. Put $\pi_k = \alpha^*(t_k) - \alpha^*(t_{k-1}) > 0$ for $k = 1, \dots, K$. Then there exists a unique tuple of positive two-sided critical boundaries $(c_1, \dots, c_K) \in \mathbb{R}_{>0}^K$ solving recursively

$$\mathbb{P}_0\bigl(|Z_1| \ge c_1\bigr) = \pi_1,$$

$$\mathbb{P}_0\bigl(|Z_1| < c_1, \dots, |Z_{k-1}| < c_{k-1}, |Z_k| \ge c_k\bigr) = \pi_k \qquad (k = 2, \dots, K).$$

Under these boundaries, the overall Type I error probability is exactly

$$\mathbb{P}_0\Bigl(\exists k \in \{1, \dots, K\},\ |Z_k| \ge c_k\Bigr) = \sum_{k=1}^K \pi_k = \alpha^*(t_K) \le \alpha.$$

Moreover, the boundary $c_k$ depends only on $(t_1, \dots, t_k)$ and $(c_1, \dots, c_{k-1})$, not on future look times $t_{k+1}, \dots, t_K$.

## Expansion

A complete expansion breaks this theorem into four leaf results: (1) Markov density propagation (Armitage–McPherson–Rowe recursive convolution integral) for the sub-density $f_k(z)$ of $Z_k$ on the continuation event $\{|Z_1| < c_1, \dots, |Z_{k-1}| < c_{k-1}\}$; (2) strict positivity of $f_k(z)$ on $\mathbb{R}$ and total mass $\int_{\mathbb{R}} f_k(z)\,dz = 1 - \alpha^*(t_{k-1}) > \pi_k$; (3) continuity and strict monotonicity of $c \mapsto \int_{|z| \ge c} f_k(z)\,dz$ from $1 - \alpha^*(t_{k-1})$ down to $0$, giving unique existence of $c_k > 0$; and (4) telescoping disjoint-event additivity over $k = 1, \dots, K$ yielding total Type I error $\alpha^*(t_K)$.

## Depends on

- [Canonical joint-normal information-time test statistics](canonical-joint-normal-information-time-statistics.md)
- [Alpha-spending function](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/group-sequential-designs-and-alpha-spending/is-alpha-spending-function.md)

## Proof depends on

- [Canonical joint-normal information-time test statistics](canonical-joint-normal-information-time-statistics.md)

## Sources

- K. K. G. Lan and D. L. DeMets, "Discrete sequential boundaries for clinical trials", *Biometrika* 70(3) (1983), 659–663, Section 2, <https://doi.org/10.1093/biomet/70.3.659>.
- P. Armitage, C. K. McPherson, and B. C. Rowe, "Repeated significance tests on accumulating data", *Journal of the Royal Statistical Society: Series A* 132(2) (1969), 235–244, <https://doi.org/10.2307/2343787>.
- C. Jennison and B. W. Turnbull, *Group Sequential Methods with Applications to Clinical Trials*, Chapman & Hall/CRC (2000), Chapters 7 and 19 (recursive numerical integration), <https://doi.org/10.1201/9780367805326>.
