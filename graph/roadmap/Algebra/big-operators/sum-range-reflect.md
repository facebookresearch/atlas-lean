# Reversing a finite sum

Let $M$ be an additive commutative monoid and $f$ a function from the
nonnegative integers to $M$. For every nonnegative integer $n$,

$$
\sum_{0 \le j < n} f(n-1-j) = \sum_{0 \le j < n} f(j).
$$

If $n=0$, both sums are empty and equal to the zero of $M$.

## Sources

- [Mathlib, `Finset.sum_range_reflect`, the additive version of `Finset.prod_range_reflect`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Intervals.lean#L156-L163).
