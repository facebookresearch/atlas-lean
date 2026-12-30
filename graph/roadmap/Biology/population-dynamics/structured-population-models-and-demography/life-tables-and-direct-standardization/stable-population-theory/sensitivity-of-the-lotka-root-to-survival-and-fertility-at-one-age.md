# Sensitivity of the Lotka root to survival and fertility at one age

Let $\mu \ge 0$ be locally integrable on $[0, \infty)$, $l(a) = \exp(-\int_0^a \mu)$, and let $m \ge 0$ be measurable, such that $\varphi = l m$ is not almost everywhere zero and
$f(s) = \int_0^\infty e^{-sa} \varphi(a)\, da$ is finite for every real $s$. Let $r$ be the real root of $f(r) = 1$ given by [Lotka's characteristic equation](lotka-characteristic-equation-unique-real-root-r-0-iff-r0-1-dominance.md), and
$\bar A = \int_0^\infty a e^{-ra} \varphi(a)\, da$. Fix an age $x \ge 0$.

1. **Mortality impulse.** For $\varepsilon \ge 0$ let $r_\varepsilon$ be the real root of $\int_0^\infty e^{-sa} \varphi(a) e^{-\varepsilon \mathbf{1}[a \ge x]}\, da = 1$: the survivorship is multiplied by
   $e^{-\varepsilon}$ at all ages from $x$ on, as after an added mortality of total size $\varepsilon$ concentrated at age $x$. If $\int_x^\infty \varphi > 0$, it exists, $r_\varepsilon \to r$ for $\varepsilon \to 0$, and
   $\lim_{\varepsilon \downarrow 0} (r_\varepsilon - r)/\varepsilon = -\frac{1}{\bar A} \int_x^\infty e^{-ra} \varphi(a)\, da$;
   if $\int_x^\infty \varphi = 0$, then $r_\varepsilon = r$ for all $\varepsilon$.
2. **Fertility impulse.** For $\varepsilon \ge 0$ let $r'_\varepsilon$ be the real root of $f(s) + \varepsilon e^{-sx} l(x) = 1$: the net maternity is increased by $\varepsilon\, l(x)$ births concentrated at age $x$. For $\varepsilon < 1$ it exists, and
   $\lim_{\varepsilon \downarrow 0} (r'_\varepsilon - r)/\varepsilon = e^{-rx} l(x)/\bar A$.

Here $0 < \bar A < \infty$.

## Depends on

- [Lotka's characteristic equation](lotka-characteristic-equation-unique-real-root-r-0-iff-r0-1-dominance.md)

## Proof depends on

- [Mean value theorem for real functions](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

A good expansion adds the derivatives for perturbations of $\mu$ and $m$ by bounded functions with compact support, and the discrete-age version for life tables.

## Sources

- The result is derived here. The two formulas are eqs. (3.22) and (3.25) of H. Caswell, *Sensitivity Analysis: Matrix Methods in Demography and Ecology*, Springer, 2019, Sec. 3.2,
  <https://doi.org/10.1007/978-3-030-10534-1> (not read; unverified).
