# Cause-specific versus subdistribution hazard identity

In a continuous competing-risks model, the Fine–Gray subdistribution hazard of a cause of interest equals the cause-specific hazard multiplied by the ratio of overall survival to one minus the cause-of-interest cumulative incidence, so it never exceeds the cause-specific hazard.

**Theorem.** Let $(T, J)$ be a continuous competing-risks event time $T > 0$ and cause $J \in \{1, \dots, K\}$ ($K \ge 2$) with overall survival function $S(t) = \mathbb{P}(T > t)$, differentiable cause-specific [cumulative incidence functions](../../competing-risks/cumulative-incidence.md) $F_j(t) = \mathbb{P}(T \le t, J = j)$ satisfying $S(t) + \sum_{j=1}^K F_j(t) = 1$, cause-1 hazard $\lambda_1(t) = F_1'(t) / S(t)$ (where $S(t) > 0$), and Fine–Gray [subdistribution hazard](../../fine-gray-subdistribution-hazards/part-02/subdist-hazard-eq.md) $\tilde{\lambda}_1(t) = F_1'(t) / (1 - F_1(t))$ (where $F_1(t) < 1$, equal to $-\frac{d}{dt}\ln(1 - F_1(t))$). For every $t \ge 0$ with $S(t) > 0$:

**1. (Exact scaling identity.)**

$$\tilde{\lambda}_1(t) = \frac{S(t)}{1 - F_1(t)}\,\lambda_1(t) = \frac{S(t)}{S(t) + \sum_{j \ne 1} F_j(t)}\,\lambda_1(t).$$

**2. (Dominance inequality.)** $0 \le \tilde{\lambda}_1(t) \le \lambda_1(t)$, with equality at a point where $\lambda_1(t) > 0$ if and only if the total competing-causes cumulative incidence $\sum_{j \ne 1} F_j(t) = 0$.

**Proof sketch.** By probability additivity, $1 - F_1(t) = S(t) + \sum_{j \ne 1} F_j(t) \ge S(t) > 0$. Substituting $F_1'(t) = S(t) \lambda_1(t)$ into $\tilde{\lambda}_1(t) = F_1'(t) / (1 - F_1(t))$ directly yields (1). Because $\sum_{j \ne 1} F_j(t) \ge 0$ and $S(t) > 0$, the multiplier $S(t) / (S(t) + \sum_{j \ne 1} F_j(t))$ lies in $(0, 1]$ and equals $1$ iff $\sum_{j \ne 1} F_j(t) = 0$, proving (2).

## Depends on

- [Cumulative incidence](../../competing-risks/cumulative-incidence.md)
- [Subdistribution hazard](../../fine-gray-subdistribution-hazards/part-02/subdist-hazard-eq.md)

## Proof depends on

- [Cumulative incidence](../../competing-risks/cumulative-incidence.md)
- [Subdistribution hazard](../../fine-gray-subdistribution-hazards/part-02/subdist-hazard-eq.md)

## Sources

- J. Beyersmann, A. Allignol, and M. Schumacher, *Competing Risks and Multistate Models with R*, Springer (2012), Chapter 3 (exact relation $\tilde{\alpha}_1(t) = (S(t) / (1 - F_1(t))) \alpha_1(t)$), <https://doi.org/10.1007/978-1-4614-2035-4>.
- P. K. Andersen, R. B. Geskus, T. de Witte, and H. Putter, "Competing risks in epidemiology: possibilities and pitfalls", *International Journal of Epidemiology* 41(3) (2012), 861–870, <https://doi.org/10.1093/ije/dyr213>.
