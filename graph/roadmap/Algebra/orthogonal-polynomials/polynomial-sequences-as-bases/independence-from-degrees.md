# Exact degrees give linear independence over a domain

Let $R$ be a nontrivial unital ring in which a nonzero factor can be cancelled on either side of a product. Multiplication in $R$ need not be commutative. Let $(P_n)_{n\ge0}$ be polynomials in a central indeterminate over $R$, with $\deg(P_n)=n$. This sequence is linearly independent in the left $R$-module $R[X]$. Explicitly, for a finite set $S\subseteq\mathbb N$ and coefficients $r_i\in R$,

$$\sum_{i\in S} r_iP_i=0\quad\Longrightarrow\quad r_i=0\quad\text{for every }i\in S.$$

There is no hypothesis that the leading coefficients are units. Linear independence alone does not assert that the sequence spans the constants or any larger degree range.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.Sequence.linearIndependent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Sequence.lean#L178 "Polynomial.Sequence.linearIndependent").
