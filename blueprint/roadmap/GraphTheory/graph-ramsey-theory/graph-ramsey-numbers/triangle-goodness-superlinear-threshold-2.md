# Negation of the last question of Erdős Problem 1182, as a statement

It is not true
that for every real number $C$, for all sufficiently large natural numbers $n$, every connected
graph $G$ on the vertex set $\{0, \dots, n - 1\}$ with at most $Cn$ edges has
$R(K_3, G) = 2n - 1$. Equivalently, there is a real number $C$ such that for infinitely many $n$
some connected graph $G$ on $\{0, \dots, n - 1\}$ with at most $Cn$ edges has
$R(K_3, G) \ne 2n - 1$. Here $R(K_3, G)$ is the Ramsey number of the pair: the least $N$ such
that every graph on $N$ vertices contains a triangle or has a complement containing a copy of
$G$, and $0$ if there is no such $N$.

Brandt proved $F(n) \le 84n$, where $F(n)$ is the largest $m$ such that every connected graph on
$n$ vertices with at most $m$ edges has $R(K_3, G) = 2n - 1$. So for all large $n$ some connected
graph on $n$ vertices with at most $84n + 1$ edges has $R(K_3, G) \ne 2n - 1$. Brandt's 1996 preprint is unrefereed.

## Sources

- T. F. Bloom, Erdős Problems, Problem #1182, https://www.erdosproblems.com/1182 (listed as "open (Lean)" in teorth/erdosproblems, data/problems.yaml at commit bfc2381fd7300aad307d8899f26c81c616edbec8, as read on 7 December 2026); resolution: S. Brandt, Expanding graphs and Ramsey numbers, preprint, Serie A Mathematik, Freie Universität Berlin, 1996 (unrefereed), F(n) ≤ 84n, as recorded on erdosproblems.com/1182: 'The upper bound was improved to F(n) ≤ 84n by Brandt ... (This resolves the final question in the negative.)', https://ftp.math.fu-berlin.de/pub/math/publ/pre/1996/pr-a-96-24.ps.
