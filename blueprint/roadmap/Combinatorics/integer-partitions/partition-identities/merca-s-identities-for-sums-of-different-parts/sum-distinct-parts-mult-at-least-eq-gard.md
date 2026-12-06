# Garden of Eden identity for $s_m$

Let $m \ge 1$ and $n$ be natural numbers. Write
$s_m(k)$ for the sum of the different parts that appear at least $m$ times in partitions of
$k$, and $G(k)$ for the number of Garden of Eden partitions of $k$, those whose Dyson rank is
at most $-2$ (so $G(0) = 0$). Then

$$
\sum_{j \ge 1,\ 3j(j+1)/2 \le n} (-1)^{j+1} s_m\bigl(n - 3j(j+1)/2\bigr)
= \sum_{j \ge 0,\ mj \le n} j\, G(n - mj).
$$

## Remarks

Ballantine states the identity for nonnegative integers $m$, $n$ and $r$ with $0 \le r < m$ (Theorem 10 (ii), p. 12, citing Merca's Corollaries 6.2 and 6.3), which forces $m \ge 1$; $r$ does not enter this identity. Her two sums run over all $j \ge 1$ and all $j \ge 0$; the statement keeps the terms whose arguments are nonnegative. She describes Garden of Eden partitions, introduced by Hopkins and Sellers, as the partitions $\lambda$ with all parts less than $\ell(\lambda) - 1$, hence those of rank at most $-2$ (p. 12).

## Sources

- Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024), Article A15, Section 1 (the definition of $s_m(n)$, p. 1) and Theorem 10 (ii), p. 12, https://math.colgate.edu/~integers/y15/y15.pdf.
