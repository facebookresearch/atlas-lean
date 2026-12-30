# Endpoint values on the form domain of a regular Sturm–Liouville operator

Let $L$ be a [regular Sturm–Liouville operator](separated-boundary-operator.md) on $[a,b]$ with coefficients $p,q,r$ and boundary angles $\alpha,\beta\in[0,\pi)$, and let $Q$ be its [quadratic form](quadratic-form-and-form-domain.md) on the form domain $\mathcal Q(L)$. For every $\varepsilon>0$ there is $C_\varepsilon<\infty$, which depends only on $\varepsilon$, $a$, $b$, $p$ and $r$, such that

$$
|f(c)|^2\le\varepsilon\int_a^bp\,|f'|^2\,dx+C_\varepsilon\,\|f\|_r^2
\qquad\text{for all }f\in\mathcal Q(L)\text{ and }c\in\{a,b\}.
$$

## Depends on

- [Quadratic form and form domain of a regular Sturm–Liouville operator](quadratic-form-and-form-domain.md)
- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)

## Proof depends on

- [A continuous function attains its minimum on a nonempty compact set](../../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): the minima of $p$ and $r$ are strictly positive.
- Integral of a product derivative on each piece (Mathlib, `intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt`).
- Addition over adjacent intervals (Mathlib, `intervalIntegral.integral_add_adjacent_intervals`).
- Norm bound for an integral and enlargement of the interval for a nonnegative integrand (Mathlib, `intervalIntegral.norm_integral_le_integral_norm`, `intervalIntegral.integral_mono_interval`).
- Comparison of interval integrals (Mathlib, `intervalIntegral.integral_mono_on`).

## Expansion

A good expansion proves the bound for the point $c$ from the fundamental theorem of calculus applied to $|f|^2$ on each piece of $f$, and then averages over the second endpoint of integration. Check the endpoint estimate against the cited problem. With $m=\min p$ and $n=\min r$, one may take $C_\varepsilon=((b-a)^{-1}+(\varepsilon m)^{-1})/n$.

## Related topics

- [Lower bound for the regular Sturm–Liouville form](lower-bound-for-the-regular-sturm-liouville-form.md)

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS, Graduate Studies in Mathematics 140, author-hosted version <https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf>, §5.4, Problem 5.23, p. 166 (not read; unverified), for an estimate of this kind. The statement and its proof are derived here.
- Mathlib, [comparison of interval integrals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L1408-L1438).
- Mathlib, [product derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean#L59-L65), [integral over adjacent intervals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L1099-L1102) and [norm bound](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L754-L756).
