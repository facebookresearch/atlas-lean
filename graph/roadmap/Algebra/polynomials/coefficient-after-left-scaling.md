# Coefficients after multiplication by a constant series on the left

Let $R$ be a unital semiring, not necessarily commutative, and let $X$ be a central indeterminate. Write $C(a)$ for the constant series with value $a\in R$. For every formal series $g\in R[[X]]$ and integer $n\ge0$, with $[X^n]$ denoting the coefficient of $X^n$,

$$[X^n]\,(C(a)g)=a[X^n]g.$$

No invertibility of $a$ is required.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`PowerSeries.coeff_C_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L257-L258).
