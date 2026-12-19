# Coefficients of a product of formal power series

Let $R$ be a unital semiring, not necessarily commutative, and $X$ a central indeterminate. For $f=\sum_{i\ge0} a_iX^i$ and $g=\sum_{j\ge0} b_jX^j$ in $R[[X]]$ and any integer $n\ge0$, the coefficient of $X^n$ is

$$[X^n]\,(fg)=\sum_{i+j=n}a_i b_j.$$

The sum is over ordered pairs of nonnegative integers, including $(0,0)$ when $n=0$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`PowerSeries.coeff_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L245-L250).
