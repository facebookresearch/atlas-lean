# The large Schröder generating series

The large Schröder generating series is the formal power series over the natural numbers whose coefficient at each natural degree $n$ is the $n$th large Schröder number. This includes degree zero: the constant coefficient is $1$.

## Idea

The initial terms are $1+2X+6X^2+⋯$. The variable marks the index: multiplication by $X$ shifts the coefficients up one degree and requires no numerical value for $X$.

## Statements

- [The large Schröder generating series](the-large-schr-der-generating-series.md) (`PowerSeries.largeSchroderSeries`)

## In Mathlib

- [`PowerSeries.largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Schroder.lean#L95 "PowerSeries.largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq") — The formal series satisfies a quadratic identity.
