# Birge-Massart rates of convergence for minimum contrast estimators

The rate of a minimum contrast estimator is governed by the fixed point of the local modulus of the empirical process: under assumptions (a)–(c) below, if $\phi_n(\varepsilon_n) \le \sqrt n\varepsilon_n^2$ and $\varepsilon_n^2 \ge 1/n$, the excess contrast is at most of order $\varepsilon_n^2$ in mean and in probability.

Let $X_1, \dots, X_n$ be i.i.d. with law $P$, $S$ a parameter set containing the minimizer $\theta_0$ of $t \mapsto P\gamma(t, \cdot)$ for a measurable contrast $\gamma$ with $P|\gamma(\theta_0, \cdot)| < \infty$, $\ell(t, \theta_0) = P\gamma(t,\cdot) - P\gamma(\theta_0,\cdot)$, and $\hat\theta_n \in S$ a measurable minimizer of $P_n\gamma(t, \cdot)$. Assume: (a) boundedness $|\gamma(t, x) - \gamma(\theta_0, x)| \le A$; (b) a pseudo-distance $d$ on $S$ with $\operatorname{Var}(\gamma(t, X) - \gamma(\theta_0, X)) \le d^2(t, \theta_0)$ and $\ell(t, \theta_0) \ge \kappa d^2(t, \theta_0)$ for some $\kappa > 0$; (c) a function $\phi_n$ with $\delta \mapsto \phi_n(\delta)/\delta$ nonincreasing such that for all $\delta > 0$, with measurable suprema,

$$
\mathbb{E}\sup_{t \in S,\ d(t, \theta_0) \le \delta}\big|(P_n - P)(\gamma(t, \cdot) - \gamma(\theta_0, \cdot))\big| \le \frac{\phi_n(\delta)}{\sqrt n},
$$

for example via entropy with bracketing of $\{\gamma(t,\cdot) - \gamma(\theta_0, \cdot)\}$.

**Theorem (Birge-Massart).** If $\varepsilon_n > 0$ satisfies $\phi_n(\varepsilon_n) \le \sqrt n\,\varepsilon_n^2$ and $\varepsilon_n^2 \ge 1/n$, then there is $C$ depending only on $A$ and $\kappa$ such that

$$
\mathbb{E}\,\ell(\hat\theta_n, \theta_0) \le C\,\varepsilon_n^{2}, \qquad \Pr\big( d(\hat\theta_n, \theta_0) > 2^{j}\varepsilon_n \big) \le C\,2^{-j} \ \ (j \ge 1).
$$

Versions allowing an approximation term for sieves $S_n \not\ni \theta_0$ are given in the source.

## Expansion

Peeling: on the shell $\{2^{j-1}\varepsilon_n < d(t, \theta_0) \le 2^j\varepsilon_n\}$, a minimizer can lie there only if the empirical process exceeds $\kappa 2^{2j-2}\varepsilon_n^2$, while its expected supremum is at most $\phi_n(2^j\varepsilon_n)/\sqrt n \le 2^j\phi_n(\varepsilon_n)/\sqrt n \le 2^j\varepsilon_n^2$ by monotonicity of $\phi_n(\delta)/\delta$; Markov's inequality bounds the shell probability by $C2^{-j}$. For the mean bound, integrate localized deviation tails of the empirical process, from a Talagrand-type refinement, over the levels of $\ell(\hat\theta_n, \theta_0)$ itself, since the assumptions do not bound $\ell$ above by a multiple of $d^2$. A good expansion adds pages for contrast functions, the peeling lemma and bracketing maximal inequalities.

## Depends on

- [Bernstein class condition for fast excess-risk rates](../localized-rademacher-and-fast-rates/bernstein-class-condition.md)
- [Empirical Covering Number](../../rademacher-complexity/empirical-covering-number.md)

## Proof depends on

- [Bartlett–Bousquet–Mendelson localized Rademacher fixed-point bound](../localized-rademacher-and-fast-rates/bbm-localized-rademacher-fixed-point-bound.md)
- [Unique positive fixed point of a sub-root function](../localized-rademacher-and-fast-rates/sub-root-unique-positive-fixed-point.md)
- [Donsker conditions](../../../../../Probability/central-limit-theorems/donsker-conditions-under-uniform-bracketing-entr/donsker-conditions.md)

## Sources

- Lucien Birge, Pascal Massart, *Rates of convergence for minimum contrast estimators*, Probability Theory and Related Fields 97(1-2) (1993), Theorem 1 (rates of convergence for minimum contrast estimators on sieves). <https://doi.org/10.1007/BF01199316>
- Aad W. van der Vaart, Jon A. Wellner, *Weak Convergence and Empirical Processes*, Springer Series in Statistics (1996), Theorem 3.2.5 (rate theorem for M-estimators via the modulus of continuity). <https://doi.org/10.1007/978-1-4757-2545-2>
