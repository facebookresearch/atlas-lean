# Cauchy–Schwarz for finite sums

Let $R$ be a linearly and strictly ordered commutative semiring in which $a\le b$ implies $b=a+c$ for some $c$. For any finite set $S$ and functions $f,g$ to $R$, $\bigl(\sum_{i\in S}f(i)g(i)\bigr)^2\le\bigl(\sum_{i\in S}f(i)^2\bigr)\bigl(\sum_{i\in S}g(i)^2\bigr)$.

## Idea

For real entries, take $g(i)=1$ on $S$. The square of the sum of the entries is bounded by $|S|$ times the sum of their squares, with [equality exactly when the entries agree](../sq-sum-eq-card-mul-sum-sq-iff.md).

## Statements

- [Cauchy–Schwarz for finite sums](statement.md) — `Finset.sum_mul_sq_le_sq_mul_sq`.
