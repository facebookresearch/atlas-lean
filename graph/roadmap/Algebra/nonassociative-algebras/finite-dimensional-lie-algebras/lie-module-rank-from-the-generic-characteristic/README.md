# Lie-module rank from the generic characteristic polynomial

Let $R$ be a nonzero commutative ring, $L$ a Lie algebra over $R$, and $M$ a representation with action $\rho:L\to\operatorname{End}_R(M)$. Assume $L$ and $M$ are finite free over $R$. Choose a basis $(b_i)_{i\in I}$ of $L$ with a finite index set $I$ and decidable equality on $I$. Introduce independent indeterminates $t_i$ and form the characteristic polynomial, in $X$, of the operator $\sum_i t_i\rho(b_i)$ after extending coefficients. The rank of this Lie module (the generic nil-rank of the family of action operators) equals the least exponent of $X$ whose coefficient in this polynomial is nonzero.

## Idea

Leaving the coordinates $t_i$ as indeterminates matters. A coefficient might vanish at a specially chosen element of $L$ without being the zero polynomial. The calculation measures the generic multiplicity of the factor $X$, not the size of a basis of $M$.

Source: Mathlib, [`LieModule.rank_eq_natTrailingDegree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Rank.lean#L68 "LieModule.rank_eq_natTrailingDegree").

## Statements

- [Lie-module rank from the generic characteristic polynomial](statement.md)
