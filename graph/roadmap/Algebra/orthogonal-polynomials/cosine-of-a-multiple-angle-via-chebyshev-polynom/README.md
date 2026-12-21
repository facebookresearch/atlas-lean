# Cosine of a multiple angle via Chebyshev polynomials

Let $T_n$ denote the real Chebyshev polynomial of the first kind, with $T_0=1$ and $T_1=X$, the indeterminate. For negative indices the recurrence runs backwards, so $T_{-m}=T_m$ for positive integers $m$. For every real angle $\theta$ and integer $n$, evaluating at $\cos\theta$ gives $T_n(\cos\theta)=\cos(n\theta)$.

## Idea

For instance, $T_3(X)=4X^3-3X$ turns the triple-angle formula into evaluation at $X=\cos\theta$.

## Statements

- [Cosine of a multiple angle via Chebyshev polynomials](statement.md) — `Polynomial.Chebyshev.T_real_cos`.
