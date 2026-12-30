# Positive multiples up to a bound

Let $H$ and $d$ be nonnegative integers. For $d>0$, the number of multiples of $d$ among the
integers from $1$ through $H$ is

$$
\#\{a\in\mathbb Z:0<a\le H,\ d\mid a\}=\left\lfloor\frac{H}{d}\right\rfloor.
$$

For $d=0$ the count is zero, with the convention that the integer quotient by zero is zero.
For $H=0$ the interval is empty.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `Mathlib/Data/Nat/Factorization/Basic.lean`, `Nat.Ioc_filter_dvd_card_eq_div`.
