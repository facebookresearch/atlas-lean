# Unit leading coefficients give spanning in every degree

Let $R$ be a unital ring, not necessarily commutative. Let $(P_n)_{n\ge0}$ be a sequence in $R[X]$ with $\deg(P_n)=n$, where $X$ is central. Suppose that for every $n\ge0$ the leading coefficient of $P_n$ is a unit of $R$. The left $R$-span of the entire sequence is $R[X]$: every polynomial $f$ can be written $\sum_{i\in S} r_iP_i$ for some finite $S\subseteq\mathbb N$ and some $r_i\in R$. The ring may have zero divisors. This is a spanning assertion; no uniqueness of the coefficients is part of its conclusion.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.Sequence.span](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Sequence.lean#L164 "Polynomial.Sequence.span").
