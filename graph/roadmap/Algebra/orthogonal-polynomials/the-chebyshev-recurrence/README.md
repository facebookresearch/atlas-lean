# The Chebyshev recurrence

Let $R$ be a commutative ring and $X$ the indeterminate of $R[X]$. The first-kind Chebyshev polynomials start at $T_0=1$ and $T_1=X$. Mathlib extends the recurrence backwards to negative indices, giving $T_{-m}=T_m$ for each positive integer $m$. For every integer $n$, the recurrence is $T_{n+1}=2XT_n-T_{n-1}$.

## Idea

Starting with $T_0=1$ and $T_1=X$, the first step gives $T_2=2X^2-1$. This computation works without dividing by two.

## Statements

- [The Chebyshev recurrence](statement.md) — `Polynomial.Chebyshev.T_add_one`.
