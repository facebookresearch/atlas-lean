# A nilpotent difference of inputs gives a nilpotent difference of polynomial values

Let $R$ and $S$ be commutative rings with identity, with $S$ an $R$-algebra. For any $P\in R[T]$ and any $a,b\in S$, use the structure map $R\to S$ on coefficients when evaluating $P$. If $a-b$ is nilpotent in $S$, then so is $P(a)-P(b)$.

In other words, if some positive power of $a-b$ is zero, then some positive power of $P(a)-P(b)$ is zero. The conclusion is nilpotence of the difference, not equality of the two values. It does not require $(a-b)^2=0$.

## Related results

- [Exact first-order evaluation at a square-zero increment](square-zero-increment.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.isNilpotent_aeval_sub_of_isNilpotent_sub](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Nilpotent.lean#L200 "Polynomial.isNilpotent_aeval_sub_of_isNilpotent_sub").
