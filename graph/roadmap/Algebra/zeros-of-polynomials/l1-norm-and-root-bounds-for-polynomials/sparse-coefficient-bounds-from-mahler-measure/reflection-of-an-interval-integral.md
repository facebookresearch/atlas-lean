# Reversing an interval by reflection

Let $E$ be a real normed vector space, $f:\mathbb R\to E$ any function, and $a,b,d\in\mathbb R$. For oriented interval integrals with respect to Lebesgue measure,

$$
\int_a^b f(d-t)\,dt=\int_{d-b}^{d-a}f(t)\,dt.
$$

Interchanging the limits changes the sign, and equal limits give zero. The integral is zero if the integrand is not interval integrable or if $E$ is not complete.

## Sources

- Mathlib: [intervalIntegral.integral_comp_sub_left](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L1059 "intervalIntegral.integral_comp_sub_left").
