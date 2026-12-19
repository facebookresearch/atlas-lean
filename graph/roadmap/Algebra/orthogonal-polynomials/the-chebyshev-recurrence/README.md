# The Chebyshev recurrence

Let $R$ be a commutative ring, $X$ the indeterminate in $R[X]$, and $T_n$ the first-kind Chebyshev polynomial over $R$ of integer index $n$. For every $n\in\mathbb Z$, $T_{n+1}=2XT_n-T_{n-1}$.

## Idea

Starting with $T_0=1$ and $T_1=X$, the first step gives $T_2=2X^2-1$. This computation works without dividing by two.

## Statements

- [The Chebyshev recurrence](statement.md) — `Polynomial.Chebyshev.T_add_one`.
