# Information-theoretic space bound for a polynomial universe

Let $c > 1$ be a real
constant and, for each $n \in \mathbb{N}$, let $U_n$ be a finite universe. When $|U_n| = n^c$, the
information-theoretic space bound
$\mathcal{B}(U_n, n) = \lceil \log_2 \binom{|U_n|}{n} \rceil$ is
$(c - 1)\, n \log_2 n + O(n)$ as $n \to \infty$: there are $K$ and $n_0$ such that
$|\mathcal{B}(U_n, n) - (c - 1)\, n \log_2 n| \le K n$ for every $n \ge n_0$ with
$|U_n| = n^c$. Here $n^c$ is the real power, so $|U_n| = n^c$ holds only for the $n$ with $n^c$ an
integer. The source estimates $\log_2 \binom{|U|}{n}$ as $n \log_2 (|U| / n) - O(n)$ for a set of
$n$ keys from any universe $U$; this statement is the case $|U_n| = n^c$ of that estimate, where
$n \log_2 (|U_n| / n) = (c - 1)\, n \log_2 n$, for the bound rounded up to a whole number of bits.

## Sources

- Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul, Guido Tagliavini, *Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once*, Journal of the ACM 70(6) (2023), arXiv:2109.04548v3 (the version read), §7, opening paragraph (p. 30).
