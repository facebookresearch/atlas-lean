# Coefficient of a formal power series

Let $R$ be a semiring with identity, not necessarily commutative, and $n$ a nonnegative integer. The $n$th coefficient map is the left $R$-linear map

$$
\operatorname{coeff}_n:R[[X]]\to R,\qquad
\sum_{i\ge 0}a_iX^i\longmapsto a_n.
$$

Here $R[[X]]$ is the space of formal power series in one variable, with scalars acting on coefficients on the left. The index $n=0$ selects the constant coefficient.

## Sources

- Mathlib, [`PowerSeries.coeff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L76 "PowerSeries.coeff").
