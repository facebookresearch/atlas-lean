# Evaluation of a polynomial difference

Let $R$ be a ring with identity, not necessarily commutative. For $P\in R[X]$ and $x\in R$ use evaluation with coefficients on the left: if $P=\sum_i a_i X^i$, then $P(x)=\sum_i a_i x^i$.

For every $P,Q\in R[X]$ and $x\in R$,

$$
(P-Q)(x)=P(x)-Q(x).
$$

## Sources

- [Mathlib, `Polynomial.eval_sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L761-L762), with the [evaluation convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L249-L257).
