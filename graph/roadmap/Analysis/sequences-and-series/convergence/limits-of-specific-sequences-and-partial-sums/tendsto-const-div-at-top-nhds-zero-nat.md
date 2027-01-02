# A constant divided by the index tends to zero

Let $K$ be a division semiring of characteristic zero with a topology for
which multiplication on $K$ and scalar multiplication by nonnegative rationals
are both jointly continuous. For each $C \in K$,

$$
\lim_{n\to\infty} \frac{C}{n}=0.
$$

Here $n$ ranges over the nonnegative integers, regarded in $K$ as multiples of
$1$. The quotient means $C$ multiplied on the right by the inverse of $n$,
with $0^{-1}=0$.

## Sources

- [Mathlib, `tendsto_const_div_atTop_nhds_zero_nat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Basic.lean#L51-L55).
