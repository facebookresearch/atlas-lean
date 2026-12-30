# Alzer–Richards identity for Fubini numbers

Let $n \in \mathbb{N}$, let $a(k)$ be
the $k$-th Fubini (ordered Bell) number and $S(r, j)$ the Stirling numbers of the second kind,
and for integers $r, k \ge 0$ let
$A(r, k) = \sum_{j=0}^{k} (-1)^j \binom{k}{j} j! \, S(r, j)$. Then

$$
\sum_{k=0}^{n-1} \binom{n}{k} a(k) \sum_{\nu=0}^{n+1} \binom{n+1}{\nu} A(n-k, \nu) +
(2^{n+1} - 1) a(n) = \sum_{k=0}^{n} \binom{n+1}{k+1} A(n, k).
$$

## Sources

- Horst Alzer and Kendall C. Richards, *Extensions of Some Combinatorial Identities and Various Related Results*, INTEGERS 25 (2025), Article A61, Theorem 7, Equation (8).

The source assumes $n \ge 1$; the case $n = 0$ (with empty outer sum) is derived here.
