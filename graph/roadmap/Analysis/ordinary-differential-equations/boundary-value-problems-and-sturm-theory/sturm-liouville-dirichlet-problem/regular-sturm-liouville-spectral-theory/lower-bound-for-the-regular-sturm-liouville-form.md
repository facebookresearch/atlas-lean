# Lower bound for the regular Sturm–Liouville form

Let $L$ be a [regular Sturm–Liouville operator](separated-boundary-operator.md) on $[a,b]$ with coefficients $p,q,r$ and boundary angles $\alpha,\beta\in[0,\pi)$, and let $Q$ be its [quadratic form](quadratic-form-and-form-domain.md) on the form domain $\mathcal Q(L)$. There is $C<\infty$ with $Q(f)\ge-C\|f\|_r^2$ for every $f\in\mathcal Q(L)$; it is independent of the sign of $\cot\alpha$ and $\cot\beta$. The constant may depend on the magnitudes of the cotangents at the nonzero angles. An angle of zero contributes no boundary term.

## Depends on

- [Quadratic form and form domain of a regular Sturm–Liouville operator](quadratic-form-and-form-domain.md)
- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)

## Proof depends on

- [Endpoint values on the form domain of a regular Sturm–Liouville operator](endpoint-estimate-on-the-form-domain.md)
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): bound $|q|/r$ on the interval.
- Comparison of interval integrals (Mathlib, `intervalIntegral.integral_mono_on`).

## Expansion

Check the endpoint estimate used in the argument against the cited problem. Write $B$ for the sum of the absolute cotangents at nonzero angles. Apply the endpoint estimate with $\varepsilon=1/(1+B)$, absorb the boundary contribution into the derivative term, and use $\max |q|/r$ to control the integral involving $q$.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.4, Problem 5.23, p. 166, for a related endpoint estimate. The lower bound is derived here.
- Mathlib, [comparison of interval integrals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L1408-L1438).
