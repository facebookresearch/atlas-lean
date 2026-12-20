# Roots of Lundberg's fundamental equation

In the setting of the [time to ruin](time-to-ruin-and-its-laplace-transform.md), with claim density $p$, finite mean $m_1$ and $c > \lambda m_1$, consider Lundberg's fundamental equation

$$\lambda + \delta - cs = \lambda \tilde p(s), \qquad s \ge 0.$$

For every $\delta > 0$ it has exactly one solution $s \in (0, \infty)$, denoted $\rho(\delta)$.

## Depends on

- [Time to ruin and its Laplace transform](time-to-ruin-and-its-laplace-transform.md): $\lambda$, $c$, $m_1$ and $\tilde p$.

## Proof depends on

- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): $\tilde p$ is convex on $[0, \infty)$, since $s \mapsto e^{-sx}$ is convex for each $x$ and integrating the pointwise convexity inequality against $p$ preserves it. So $f(s) = \lambda \tilde p(s) - \lambda - \delta + cs$ is convex.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): $\tilde p$ is continuous on $[0, \infty)$ (bound $p$).
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): for $\delta > 0$, $f(0) = -\delta < 0$ and $f(s) \ge cs - \lambda - \delta > 0$ for $s > (\lambda + \delta)/c$, so $f$ has a zero in $(0, \infty)$. It has only one: if $0 < a < b$ were both zeros, convexity would give $f(a) \le (1 - a/b) f(0) + (a/b) f(b) < 0$.

## Sources

- D. C. M. Dickson and G. E. Willmot, "The density of the time to ruin in the classical Poisson risk model", *ASTIN Bulletin* 35(1):45–60, 2005, <https://doi.org/10.2143/AST.35.1.583165>, Section 2 (Lundberg's fundamental equation and its root $\rho = \rho(\delta)$).
